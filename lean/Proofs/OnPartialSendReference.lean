import Reference.ScoreValid
import Requirements.OnPartialSend

namespace Libp2p.OnPartialSend

theorem peerNat (q : Request) : (peer q).toNat = index q := by
  unfold peer index Slot.Handle.index
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem peerWord (q : Request) : peer q = word (index q) := by
  unfold word
  rw [← peerNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem countWord {q : Request} (v : Valid q) :
    (peer q < word q.peers.count) ↔ index q < q.peers.count := by
  rw [BitVec.lt_def, peerNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := v.peers.countLimit; omega)]

theorem liveIff (q : Request) : live q ↔
    Slot.Header.generation (q.header (row q)) = Slot.Handle.generation q.handle ∧
      Slot.Header.live (q.header (row q)) = Peer.connected.toNat := by
  unfold live Slot.Header.generation Slot.Handle.generation Slot.Header.live expected
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change _ = (_ + 4294967296) % 2^64 ↔ _ ∧ _ = 1
  have := q.handle.isLt
  omega

theorem connectedIff {q : Request} (v : Valid q) :
    connected q ↔ index q < q.peers.count ∧ live q := by
  have nz : row q ≠ 0 := by
    have := v.peers.startAfterHeader
    unfold row
    omega
  unfold connected Peer.lookup
  rw [liveIff]
  change (if index q < q.peers.count then
      if Slot.Header.generation (q.header (row q)) = Slot.Handle.generation q.handle ∧
        Slot.Header.live (q.header (row q)) = Peer.connected.toNat then row q else 0
    else 0) ≠ 0 ↔ _
  split
  · rename_i h
    split <;> simp_all
  · rename_i h
    simp [h]

private theorem lookupBound (k : TopicFind.Request) (i : Nat) (xs : List TopicFind.Entry)
    (h : TopicFind.lookup k i xs ≠ TopicFind.sentinel) :
    (TopicFind.lookup k i xs).toNat < i + xs.length := by
  induction xs generalizing i with
  | nil => exact (h rfl).elim
  | cons e es ih =>
    simp only [TopicFind.lookup,List.length_cons] at h ⊢
    split at h
    · rename_i eq
      rw [if_pos eq,BitVec.toNat_ofNat]
      have := Nat.mod_le i (2^64)
      omega
    · rename_i ne
      rw [if_neg ne]
      have := ih _ h
      omega

theorem topicBound {q : Request} (h : found q) : (topic q).toNat < q.key.entries.length := by
  simpa [Nat.zero_add] using lookupBound q.key 0 q.key.entries h


theorem selection_approved {q : Request} {f : Bool} (eq : selection q = some f) :
    approved q := by
  by_cases h : approved q
  · exact h
  · simp [selection,h] at eq

theorem descriptor_selected {q : Request} {f : Bool} (eq : selection q = some f) :
    decide (includeMessage q) = f := by
  rw [selection,if_pos (selection_approved eq)] at eq
  split at eq
  · simp_all
  · split at eq <;> simp_all

theorem extension (q : Request) :
    negotiated q ↔ PartialFlags.negotiated q.flags = true := by
  change q.flags &&& 64#64 ≠ 0 ↔ q.flags.getLsbD 6 = true
  rw [show (64#64) = BitVec.twoPow 64 6 from rfl,BitVec.and_twoPow]
  cases q.flags.getLsbD 6 <;> decide

theorem subscribed (q : Request) :
    wants q ↔ PartialFlags.requests q.membership = true := by
  change q.membership &&& 8#64 ≠ 0 ↔ q.membership.getLsbD 3 = true
  rw [show (8#64) = BitVec.twoPow 64 3 from rfl,BitVec.and_twoPow]
  cases q.membership.getLsbD 3 <;> decide

end Libp2p.OnPartialSend
