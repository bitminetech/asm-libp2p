import Proofs.QAckedARM64Trace
import Proofs.MplexHeaderARM64

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open QStreamBind (stateStartField stateCountField mapField)
open VarintLength.ARM64 (write8_allPerm)

variable [placement : Placement]

omit placement in
theorem spill_agree (s : State) (i : Fin 14) (m : Memory)
    {a : Val} {n : Nat} (sep : Disjoint a n (frame s) 112) :
    Agree (spill s m i) m a n := by
  apply Agree.write64 (fun _ _ => rfl)
  intro p region inSlot
  exact sep p region (subspan (show 8 * i.val + 8 ≤ 112 by have := i.isLt; omega) inSlot)

omit placement in
theorem spills_agree (s : State) (m : Memory) (is : List (Fin 14))
    {a : Val} {n : Nat} (sep : Disjoint a n (frame s) 112) :
    Agree (is.foldl (spill s) m) m a n := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    exact (ih (spill s m i)).trans (spill_agree s i m sep)

omit placement in
theorem spent_agree (s : State) (k : Nat) {a : Val} {n : Nat}
    (sep : Disjoint a n (frame s) 112) : Agree (spent s k) s.mem a n :=
  spills_agree s s.mem _ sep

omit placement in
theorem spent_canWrite (s : State) (k : Nat) (a : Val) (n : Nat) :
    (spent s k).canWrite a n = s.mem.canWrite a n := by
  unfold spent
  generalize (List.finRange 14).take k = is
  suffices ∀ m : Memory, (List.foldl (spill s) m is).canWrite a n = m.canWrite a n from this _
  intro m
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
    refine (ih _).trans ?_
    simp only [spill, Memory.write64, Memory.canWrite, write8_allPerm]

omit placement in
theorem spent_canRead (s : State) (k : Nat) (a : Val) (n : Nat)
    (grant : s.mem.canRead a n = true) : (spent s k).canRead a n = true := by
  unfold spent
  generalize (List.finRange 14).take k = is
  suffices ∀ m : Memory, m.canRead a n = true →
      (List.foldl (spill s) m is).canRead a n = true from this _ grant
  intro m h
  induction is generalizing m with
  | nil => exact h
  | cons i is ih =>
    exact ih _ (write64_canRead m _ a _ n h)

theorem spent_loaded {base : Val} {s : State} {q : QStreamOf.Lookup}
    (entry : Entry base s q) (k : Nat) : HasImage base (spent s k) := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.wrapper i
  have stock := (spent_agree s k entry.wrapperFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨align, stock.canExec.trans exec, stock.read32.trans word⟩

theorem spent_leaf {base : Val} {s : State} {q : QStreamOf.Lookup}
    (entry : Entry base s q) (k : Nat) : QStreamOf.ARM64.HasImage (leaf base) (spent s k) := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.callee i
  have stock := (spent_agree s k entry.calleeFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have : i.val < 23 := i.isLt; omega)
  exact ⟨align, stock.canExec.trans exec, stock.read32.trans word⟩

omit placement in
theorem slot_separate (s : State) (i j : Fin 14) (ne : i ≠ j) :
    Disjoint (slot s i) 8 (slot s j) 8 := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have addresses : frame s + BitVec.ofNat 64 (8 * i.val + x) =
      frame s + BitVec.ofNat 64 (8 * j.val + y) := by
    simpa only [slot, BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s)).mp addresses)
  have hi : 8 * i.val + x < 2^64 := by have := i.isLt; omega
  have hj : 8 * j.val + y < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at same
  exact ne (Fin.ext (by omega))

omit placement in
theorem spent_input (s : State) :
    (spent s 13).read64 (slot s 12) = s.mem.read64 (ack s) := by
  change ((spent s 12).write64 (slot s 12) (s.mem.read64 (ack s))).read64 (slot s 12) = _
  exact VarintLength.ARM64.read64_after_write64 _ _ _

structure Prepared (base : Val) (s t : State) : Prop where
  mem : t.mem = spent s 13
  code : t.pc = leaf base
  input : t.readReg64 (Reg.gpr 1) = slot s 12
  output : t.readReg64 (Reg.gpr 2) = slot s 13
  state : t.readReg64 .x0 = node s
  stack : t.sp = frame s
  running : t.status = s.status
  link : t.readReg64 .lr = site base 15

omit placement in
theorem frame_nat (s : State) (fits : 112 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 112 := by
  unfold frame
  rw [BitVec.toNat_sub]
  have spBound := s.sp.isLt
  change (2 ^ 64 - 112 + s.sp.toNat) % 2^64 = _
  have n : 2 ^ 64 - 112 + s.sp.toNat = (s.sp.toNat - 112) + 2 ^ 64 := by omega
  rw [n, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

omit placement in
private theorem slot_nat (s : State) (fits : 112 ≤ s.sp.toNat) (i : Fin 14) :
    (slot s i).toNat = (s.sp.toNat - 112) + 8 * i.val := by
  unfold slot
  rw [BitVec.toNat_add, frame_nat s fits, BitVec.toNat_ofNat]
  have spBound := s.sp.isLt
  have iBound := i.isLt
  rw [Nat.mod_eq_of_lt (by omega : 8 * i.val < 2^64), Nat.mod_eq_of_lt (by omega)]

omit placement in
theorem plainApart {p q : Val} {n m : Nat} (apart : Disjoint p n q m) :
    QStreamOf.ARM64.SpanApart p n q m := by
  intro i j eq
  exact apart _ ⟨i.val, i.isLt, rfl⟩ ⟨j.val, j.isLt, eq⟩

omit placement in
private theorem slotWithin {s : State} (i : Fin 14) {a : Val}
    (member : Span (slot s i) 8 a) : Span (frame s) 112 a :=
  subspan (show 8 * i.val + 8 ≤ 112 by have := i.isLt; omega) member


theorem lookup_entry {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (entry : Entry base s q) (ready : Prepared base s t) :
    QStreamOf.ARM64.Entry (leaf base) t q := by
  have spBound := s.sp.isLt
  have frameSize := entry.hasFrame
  have frameAlignment := entry.stackAligned
  have fieldAgree (off bytes : Nat) (bound : off + bytes ≤ q.extent) :
      Agree t.mem s.mem (field s off) bytes := by
    rw [ready.mem]
    exact (spent_agree s 13 entry.stateFrame).subspan bound
  have stateAddr (off : Nat) : QStreamOf.ARM64.stateAddr t off = field s off := by
    unfold QStreamOf.ARM64.stateAddr field
    rw [ready.state]
  have inputAddr : QStreamOf.ARM64.inputAddr t = slot s 12 := ready.input
  have outputAddr : QStreamOf.ARM64.outputAddr t = slot s 13 := ready.output
  have header : 2008 ≤ q.extent := by
    have h := q.layout.streams.startAfterHeader
    have b := q.layout.streams.inState
    change 2008 ≤ q.geometry.start at h
    omega
  refine {
    loaded := ready.mem.symm ▸ spent_leaf entry 13
    running := ready.running.trans entry.running
    pc := ready.code
    stateSpan := ready.state.symm ▸ entry.stateExtent
    inputSpan := ?_
    outputSpan := ?_
    stateAligned := ready.state.symm ▸ entry.nodeAligned
    inputAligned := ?_
    outputAligned := ?_
    stackAligned := ?_
    returnOutside := ?_
    outputState := ?_
    outputInput := ?_
    outputCode := ?_
    inputReadable := ?_
    countReadable := ?_
    startReadable := ?_
    mapReadable := ?_
    indexReadable := ?_
    liveReadable := ?_
    idReadable := ?_
    handleWord := ?_
    countWord := ?_
    startWord := ?_
    mapWord := ?_
    indexWord := ?_
    liveWord := ?_
    idWord := ?_
    outputWritable := ?_
  }
  · rw [inputAddr, slot_nat s frameSize]; change s.sp.toNat - 112 + 96 + 8 ≤ 2^64; omega
  · rw [outputAddr, slot_nat s frameSize]; change s.sp.toNat - 112 + 104 + 8 ≤ 2^64; omega
  · rw [inputAddr, slot_nat s frameSize]; change (s.sp.toNat - 112 + 96) % 8 = 0; omega
  · rw [outputAddr, slot_nat s frameSize]; change (s.sp.toNat - 112 + 104) % 8 = 0; omega
  · rw [ready.stack, frame_nat s frameSize]; omega
  · intro i same
    have hi : i.val < 23 := i.isLt
    rw [ready.link] at same
    exact entry.codeSeparate _ ⟨60, by decide, rfl⟩ ⟨4 * i.val, by omega, same⟩
  · rw [outputAddr, ready.state]
    exact plainApart fun a stack state => entry.stateFrame a state (slotWithin 13 stack)
  · rw [outputAddr, inputAddr]
    exact plainApart (slot_separate s 13 12 (by decide))
  · rw [outputAddr]
    exact plainApart fun a stack code => entry.calleeFrame a code (slotWithin 13 stack)
  · rw [inputAddr, ready.mem]; exact spent_canRead s 13 _ _ (entry.stackRead 12)
  · rw [stateAddr, ready.mem]; exact spent_canRead s 13 _ _ entry.countReadable
  · rw [stateAddr, ready.mem]; exact spent_canRead s 13 _ _ entry.startReadable
  · rw [stateAddr, ready.mem]; exact spent_canRead s 13 _ _ entry.mapReadable
  · intro h; rw [stateAddr, ready.mem]; exact spent_canRead s 13 _ _ (entry.indexReadable h)
  · intro h; rw [stateAddr, ready.mem]; exact spent_canRead s 13 _ _ (entry.liveReadable h)
  · intro h live; rw [stateAddr, ready.mem]; exact spent_canRead s 13 _ _ (entry.idReadable h live)
  · rw [inputAddr, ready.mem, spent_input, entry.handleWord]
  · rw [stateAddr, (fieldAgree stateCountField 8 (by change 1328 ≤ q.extent; omega)).read64]
    exact entry.countWord
  · rw [stateAddr, (fieldAgree stateStartField 8 (by change 1320 ≤ q.extent; omega)).read64]
    exact entry.startWord
  · rw [stateAddr, (fieldAgree mapField 8 (by change 1496 ≤ q.extent; omega)).read64]
    exact entry.mapWord
  · intro h
    rw [stateAddr, (fieldAgree q.mapWord 4 (q.map_fits h).1).read32]
    exact entry.indexWord h
  · intro h
    have fits := (q.record_fits h).2.1
    rw [stateAddr, (fieldAgree _ 4 (by unfold QStreamOf.liveField; omega)).read32]
    exact entry.liveWord h
  · intro h live
    rw [stateAddr, (fieldAgree (q.slot + QStreamOf.idField) 8 (q.record_fits h).2.1).read64]
    exact entry.idWord h live
  · rw [outputAddr, ready.mem, spent_canWrite]; exact entry.stackWrite 13

theorem lookup_trace {base : Val} {s t : State} (q : QStreamOf.Lookup)
    (ready : Prepared base s t) :
    (QStreamOf.ARM64.callTrace (leaf base) t q).map leafAccess = lookupTrace base s q := by
  unfold QStreamOf.ARM64.callTrace lookupTrace
  rw [List.map_map]
  apply List.map_congr_left
  intro i member
  have bound : i < 23 := by
    unfold QStreamOf.ARM64.path at member
    split at member
    · split at member
      · split at member
        · split at member <;> simp at member <;> omega
        · simp at member; omega
      · simp at member; omega
    · simp at member; omega
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [QStreamOf.ARM64.eventAt, QStreamOf.ARM64.stateAddr,
      QStreamOf.ARM64.inputAddr, QStreamOf.ARM64.outputAddr, leafAccess, field,
      ready.state, ready.input, ready.output, site]

end Libp2p.QAcked.ARM64
