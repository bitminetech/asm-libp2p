import Proofs.ConnHandleARM64Steps

namespace Libp2p.ConnHandle.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (write8_allPerm)
open Handle.ARM64 (x3 load store write)

variable [placement : Placement]

abbrev StackWord := Fin 5

def slot (s : State) (i : StackWord) : Val :=
  frame s + BitVec.ofNat 64 (8 * i.val)

def saved (s : State) (i : StackWord) : Val :=
  match i.val with
  | 0 => s.readReg64 .x29
  | 1 => s.readReg64 .lr
  | 2 => s.mem.read64 (input s)
  | 3 => s.mem.read64 (node s + 1296#64)
  | _ => 0x1b1fb1fb2

def spill (s : State) (m : Memory) (i : StackWord) : Memory :=
  m.write64 (slot s i) (saved s i)

def spent (s : State) (n : Nat) : Memory :=
  (([0, 1, 2, 3, 4] : List StackWord).take n).foldl (spill s) s.mem

omit placement in
theorem spill_agree (s : State) (i : StackWord) (m : Memory)
    {a : Val} {n : Nat} (sep : Disjoint a n (frame s) 48) :
    Agree (spill s m i) m a n := by
  apply Agree.write64 (fun _ _ => rfl)
  intro p region inSlot
  exact sep p region (subspan (show 8 * i.val + 8 ≤ 48 by have := i.isLt; omega) inSlot)

omit placement in
theorem spills_agree (s : State) (m : Memory) (is : List StackWord)
    {a : Val} {n : Nat} (sep : Disjoint a n (frame s) 48) :
    Agree (is.foldl (spill s) m) m a n := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    exact (ih (spill s m i)).trans (spill_agree s i m sep)

omit placement in
theorem spent_agree (s : State) (k : Nat) {a : Val} {n : Nat}
    (sep : Disjoint a n (frame s) 48) : Agree (spent s k) s.mem a n :=
  spills_agree s s.mem _ sep

omit placement in
theorem spill_canWrite (s : State) (m : Memory) (i : StackWord) (a : Val) (n : Nat) :
    (spill s m i).canWrite a n = m.canWrite a n := by
  simp only [spill, Memory.write64, Memory.canWrite, write8_allPerm]

omit placement in
theorem spent_canWrite (s : State) (k : Nat) (a : Val) (n : Nat) :
    (spent s k).canWrite a n = s.mem.canWrite a n := by
  unfold spent
  generalize ([0, 1, 2, 3, 4] : List StackWord).take k = is
  suffices ∀ m : Memory, (List.foldl (spill s) m is).canWrite a n = m.canWrite a n from this _
  intro m
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
    exact (ih _).trans (spill_canWrite s m i a n)

omit placement in
theorem spent_canRead (s : State) (k : Nat) (a : Val) (n : Nat)
    (grant : s.mem.canRead a n = true) : (spent s k).canRead a n = true := by
  unfold spent
  generalize ([0, 1, 2, 3, 4] : List StackWord).take k = is
  suffices ∀ m : Memory, m.canRead a n = true →
      (List.foldl (spill s) m is).canRead a n = true from this _ grant
  intro m h
  induction is generalizing m with
  | nil => exact h
  | cons i is ih =>
    exact ih _ (write64_canRead m _ a _ n h)

omit placement in
theorem spent_input (s : State) (k : Nat) (sep : Disjoint (input s) 8 (frame s) 48) :
    (spent s k).read64 (input s) = s.mem.read64 (input s) :=
  (spent_agree s k sep).read64

theorem spent_loaded {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) (k : Nat) : HasImage base (spent s k) := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.wrapper i
  have stock := (spent_agree s k entry.wrapperFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨align, stock.canExec.trans exec, stock.read32.trans word⟩

theorem spent_leaf {base : Val} {s : State} {extent : Nat} {pick : Selection extent}
    (entry : Entry base s extent pick) (k : Nat) : Handle.ARM64.HasImage (leaf base) (spent s k) := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.callee i
  have stock := (spent_agree s k entry.calleeFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have : i.val < 11 := i.isLt; omega)
  exact ⟨align, stock.canExec.trans exec, stock.read32.trans word⟩

omit placement in
theorem slot_separate (s : State) (i j : StackWord) (ne : i ≠ j) :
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
theorem spills_other (s : State) (i : StackWord) (m : Memory) (is : List StackWord)
    (different : i ∉ is) : Agree (is.foldl (spill s) m) m (slot s i) 8 := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons j is ih =>
    have apart := slot_separate s i j (fun e => different (by simp [e]))
    exact (ih (spill s m j) (fun h => different (by simp [h]))).trans
      (Agree.write64 (fun _ _ => rfl) apart)

omit placement in
private theorem read_spill (s : State) (m : Memory) (i : StackWord) :
    (spill s m i).read64 (slot s i) = saved s i :=
  VarintLength.ARM64.read64_after_write64 m (slot s i) (saved s i)

omit placement in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
theorem spent_word (s : State) (i : StackWord) : (spent s 5).read64 (slot s i) = saved s i := by
  have iCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    have b := i.isLt
    have e : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    rcases e with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  rcases iCases with rfl | rfl | rfl | rfl | rfl <;>
    simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
  · have h : Agree (spill s (spill s (spill s (spill s (spill s s.mem 0) 1) 2) 3) 4)
        (spill s s.mem 0) (slot s 0) 8 :=
      spills_other s 0 (spill s s.mem 0) [1,2,3,4] (by decide)
    exact h.read64.trans (read_spill s s.mem 0)
  · have h := (spills_other s 1 (spill s (spill s s.mem 0) 1) [2,3,4] (by decide)).read64
    simp only [List.foldl_cons, List.foldl_nil] at h
    exact h.trans (read_spill s (spill s s.mem 0) 1)
  · have h := (spills_other s 2 (spill s (spill s (spill s s.mem 0) 1) 2) [3,4] (by decide)).read64
    simp only [List.foldl_cons, List.foldl_nil] at h
    exact h.trans (read_spill s (spill s (spill s s.mem 0) 1) 2)
  · have h := (spills_other s 3 (spill s (spill s (spill s (spill s s.mem 0) 1) 2) 3) [4] (by decide)).read64
    simp only [List.foldl_cons, List.foldl_nil] at h
    exact h.trans (read_spill s (spill s (spill s (spill s s.mem 0) 1) 2) 3)
  · exact read_spill s (spill s (spill s (spill s (spill s s.mem 0) 1) 2) 3) 4

end Libp2p.ConnHandle.ARM64
