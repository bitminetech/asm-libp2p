import Reference.QStreamOf

namespace Libp2p.QAcked

/-- The dispatch copies these two aligned words out of the State-owned action list. -/
def ackBytes : Nat := 16
def handleField : Nat := 0
def countField : Nat := 8
def quicActionBytes : Nat := 32
def quicHandleField : Nat := 16
def quicCountField : Nat := 24
def flightField : Nat := 360

def remaining (flight count : Nat) : Nat := flight - count

def remainingWord (flight count : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (remaining flight.toNat count.toNat)

theorem remaining_fits (flight count : BitVec 64) :
    remaining flight.toNat count.toNat < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) flight.isLt

theorem subtract_clamped (flight count : BitVec 64) :
    flight - (if count.toNat < flight.toNat then count else flight) = remainingWord flight count := by
  by_cases less : count.toNat < flight.toNat
  · rw [if_pos less]
    apply BitVec.eq_of_toNat_eq
    unfold remainingWord remaining
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have countFits := count.isLt
    have noWrap : 2^64 - count.toNat + flight.toNat = flight.toNat - count.toNat + 2^64 := by omega
    rw [noWrap, Nat.add_mod_right]
  · rw [if_neg less, BitVec.sub_self]
    unfold remainingWord remaining
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt less)]

def changedWord (lookup : QStreamOf.Lookup) (flight count : BitVec 64) :
    Option (Nat × BitVec 64) :=
  if lookup.result = 0 then none
  else some (lookup.slot + flightField, remainingWord flight count)

theorem flight_fits (lookup : QStreamOf.Lookup) (present : lookup.result ≠ 0) :
    lookup.slot + flightField + 8 ≤ lookup.extent ∧
    (lookup.slot + flightField) % 8 = 0 := by
  have index := (lookup.result_eq_offset.mp present).2.1
  have layout := lookup.layout.streams
  have valid : StreamAt.Layout lookup.extent lookup.geometry.start lookup.geometry.count :=
    ⟨layout.aligned, layout.startAfterHeader, layout.countLimit, layout.inState⟩
  have extent := StreamAt.recordFits valid index
  have aligned := StreamAt.aligned valid lookup.index.toNat
  change lookup.slot + 368 ≤ lookup.extent at extent
  change lookup.slot % 8 = 0 at aligned
  unfold flightField
  refine ⟨extent, ?_⟩
  omega

/-- RV64 uses the borrow bit to mask the modular subtraction. -/
theorem subtract_masked (flight count : BitVec 64) :
    (flight - count) &&& ((if flight.toNat < count.toNat then 1#64 else 0#64) - 1) =
      remainingWord flight count := by
  by_cases underflow : flight.toNat < count.toNat
  · rw [if_pos underflow]
    change (flight - count) &&& (1#64 - 1#64) = _
    rw [BitVec.sub_self, BitVec.and_zero]
    unfold remainingWord remaining
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt underflow)]
  · rw [if_neg underflow]
    change (flight - count) &&& (0#64 - 1#64) = _
    have mask : 0#64 - 1#64 = -1#64 := by decide
    rw [mask, show -1#64 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
    apply BitVec.eq_of_toNat_eq
    unfold remainingWord remaining
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have countFits := count.isLt
    have noWrap : 2^64 - count.toNat + flight.toNat = flight.toNat - count.toNat + 2^64 := by omega
    rw [noWrap, Nat.add_mod_right]

theorem dispatch_fields_fit : quicHandleField + 8 ≤ quicActionBytes ∧
    quicCountField + 8 ≤ quicActionBytes ∧ handleField + 8 ≤ ackBytes ∧ countField + 8 ≤ ackBytes := by
  decide

theorem result_fits (q : QStreamOf.Lookup) : q.result < 2^64 := by
  by_cases certain : q.result = 0
  · rw [certain]; decide
  · obtain ⟨key, index, live, same⟩ := q.result_eq_offset.mp certain
    have fit := (q.record_fits index).2.1
    have stateFit := q.layout.streams.extentFits
    have exactResult : q.result = q.slot := by simp only [QStreamOf.Lookup.result, key, index, same, if_true, if_pos live]
    rw [exactResult]
    omega

theorem result_word (q : QStreamOf.Lookup) :
    BitVec.ofNat 64 q.result = 0#64 ↔ q.result = 0 := by
  constructor
  · intro h
    have projected := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (result_fits q)] using projected
  · intro h
    rw [h]

end Libp2p.QAcked
