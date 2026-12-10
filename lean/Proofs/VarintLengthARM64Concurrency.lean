import Proofs.VarintLengthARM64
import Requirements.VarintLengthARM64Equal
namespace Libp2p.VarintLength.ARM64
open Arm64
/-- Independent byte stores commute (adapted from asm-discv5). -/
theorem write8_commute (m : Memory) (a b : BitVec 64) (left right : BitVec 8) (disjoint : a ≠ b) :
    (m.write8 a left).write8 b right = (m.write8 b right).write8 a left := by
  ext p
  by_cases x : p = a
  · subst p
    simp [Memory.write8, Memory.rawPerm, disjoint]
  · by_cases y : p = b
    · subst p
      simp [Memory.write8, Memory.rawPerm, disjoint.symm]
    · simp [Memory.write8, x, y]

theorem write64_commute_patch (m : Memory) (p a : BitVec 64) (v : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 8, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.write8 a b).write64 p v = (m.write64 p v).write8 a b := by
  have h0 := apart 0
  change a ≠ p + 0#64 at h0
  have h1 := apart 1
  change a ≠ p + 1#64 at h1
  have h2 := apart 2
  change a ≠ p + 2#64 at h2
  have h3 := apart 3
  change a ≠ p + 3#64 at h3
  have h4 := apart 4
  change a ≠ p + 4#64 at h4
  have h5 := apart 5
  change a ≠ p + 5#64 at h5
  have h6 := apart 6
  change a ≠ p + 6#64 at h6
  have h7 := apart 7
  change a ≠ p + 7#64 at h7
  simp only [Memory.write64, write8_commute _ a (p + 0#64) b _ h0,
    write8_commute _ a (p + 1#64) b _ h1,
    write8_commute _ a (p + 2#64) b _ h2,
    write8_commute _ a (p + 3#64) b _ h3,
    write8_commute _ a (p + 4#64) b _ h4,
    write8_commute _ a (p + 5#64) b _ h5,
    write8_commute _ a (p + 6#64) b _ h6,
    write8_commute _ a (p + 7#64) b _ h7]

theorem read64_patch (m : Memory) (p a : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    (m.write8 a b).read64 p = m.read64 p := by
  have cell (i : Fin 8) : (m.write8 a b).cells (p + BitVec.ofNat 64 i.val) =
      m.cells (p + BitVec.ofNat 64 i.val) := by simp [Memory.write8, apart i]
  have h0 := cell 0
  change (m.write8 a b).cells (p + 0#64) = m.cells (p + 0#64) at h0
  have h1 := cell 1
  change (m.write8 a b).cells (p + 1#64) = m.cells (p + 1#64) at h1
  have h2 := cell 2
  change (m.write8 a b).cells (p + 2#64) = m.cells (p + 2#64) at h2
  have h3 := cell 3
  change (m.write8 a b).cells (p + 3#64) = m.cells (p + 3#64) at h3
  have h4 := cell 4
  change (m.write8 a b).cells (p + 4#64) = m.cells (p + 4#64) at h4
  have h5 := cell 5
  change (m.write8 a b).cells (p + 5#64) = m.cells (p + 5#64) at h5
  have h6 := cell 6
  change (m.write8 a b).cells (p + 6#64) = m.cells (p + 6#64) at h6
  have h7 := cell 7
  change (m.write8 a b).cells (p + 7#64) = m.cells (p + 7#64) at h7
  simp only [Memory.read64, Memory.read8]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
theorem canRead_patch (m : Memory) (p a : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    (m.write8 a b).canRead p 8 = m.canRead p 8 := by
  have cell (i : Fin 8) : (m.write8 a b).cells (p + BitVec.ofNat 64 i.val) =
      m.cells (p + BitVec.ofNat 64 i.val) := by simp [Memory.write8, apart i]
  have h0 := cell 0
  change (m.write8 a b).cells (p + 0#64) = m.cells (p + 0#64) at h0
  have h1 := cell 1
  change (m.write8 a b).cells (p + 1#64) = m.cells (p + 1#64) at h1
  have h2 := cell 2
  change (m.write8 a b).cells (p + 2#64) = m.cells (p + 2#64) at h2
  have h3 := cell 3
  change (m.write8 a b).cells (p + 3#64) = m.cells (p + 3#64) at h3
  have h4 := cell 4
  change (m.write8 a b).cells (p + 4#64) = m.cells (p + 4#64) at h4
  have h5 := cell 5
  change (m.write8 a b).cells (p + 5#64) = m.cells (p + 5#64) at h5
  have h6 := cell 6
  change (m.write8 a b).cells (p + 6#64) = m.cells (p + 6#64) at h6
  have h7 := cell 7
  change (m.write8 a b).cells (p + 7#64) = m.cells (p + 7#64) at h7
  simp only [BitVec.add_zero] at h0
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree,
    BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]


def patchState (s : State) (a : BitVec 64) (b : BitVec 8) : State :=
  s.setMem (s.mem.write8 a b)

theorem write8_perm (m : Memory) (p a : BitVec 64) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

theorem write8_allPerm (m : Memory) (a p : BitVec 64) (b : BitVec 8)
    (perm : Option Perm → Bool) (n : Nat) :
    (m.write8 a b).allPerm perm p n = m.allPerm perm p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, write8_perm, ih]

theorem fetch_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (stable : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  have cell (j : Fin 4) : (s.mem.write8 a b).cells (s.pc + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.pc + BitVec.ofNat 64 j.val) := by simp [Memory.write8, stable j]
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (s.mem.write8 a b).cells (s.pc + 0#64) = s.mem.cells (s.pc + 0#64) at h0
  change (s.mem.write8 a b).cells (s.pc + 1#64) = s.mem.cells (s.pc + 1#64) at h1
  change (s.mem.write8 a b).cells (s.pc + 2#64) = s.mem.cells (s.pc + 2#64) at h2
  change (s.mem.write8 a b).cells (s.pc + 3#64) = s.mem.cells (s.pc + 3#64) at h3
  change (program base).fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, Memory.canExec, write8_allPerm, Memory.read32, Memory.read8,
    h0, h1, h2, h3]

def accessGranted (s : State) (inst : Instr) : Prop :=
  match inst with
  | .ldr _ _ _ _ mode => s.mem.canRead (evalAddrMode s mode).1 8 = true
  | .str _ _ mode => s.mem.canWrite (evalAddrMode s mode).1 8 = true
  | _ => True

/-- Disjoint outputs commute, including their permission metadata. -/
theorem write64_commute (m : Memory) (p q : BitVec 64) (v w : BitVec 64)
    (apart : ∀ i j : Fin 8, q + BitVec.ofNat 64 i.val ≠ p + BitVec.ofNat 64 j.val) :
    (m.write64 p v).write64 q w = (m.write64 q w).write64 p v := by
  have h0 : ∀ j : Fin 8, q + 0#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 0
  have h1 : ∀ j : Fin 8, q + 1#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 1
  have h2 : ∀ j : Fin 8, q + 2#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 2
  have h3 : ∀ j : Fin 8, q + 3#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 3
  have h4 : ∀ j : Fin 8, q + 4#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 4
  have h5 : ∀ j : Fin 8, q + 5#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 5
  have h6 : ∀ j : Fin 8, q + 6#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 6
  have h7 : ∀ j : Fin 8, q + 7#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 7
  change ((((((((m.write64 p v).write8 (q + 0#64) (w.extractLsb' 0 8)).write8 (q + 1#64) (w.extractLsb' 8 8)).write8 (q + 2#64) (w.extractLsb' 16 8)).write8 (q + 3#64) (w.extractLsb' 24 8)).write8 (q + 4#64) (w.extractLsb' 32 8)).write8 (q + 5#64) (w.extractLsb' 40 8)).write8 (q + 6#64) (w.extractLsb' 48 8)).write8 (q + 7#64) (w.extractLsb' 56 8) = (((((((((m).write8 (q + 0#64) (w.extractLsb' 0 8)).write8 (q + 1#64) (w.extractLsb' 8 8)).write8 (q + 2#64) (w.extractLsb' 16 8)).write8 (q + 3#64) (w.extractLsb' 24 8)).write8 (q + 4#64) (w.extractLsb' 32 8)).write8 (q + 5#64) (w.extractLsb' 40 8)).write8 (q + 6#64) (w.extractLsb' 48 8)).write8 (q + 7#64) (w.extractLsb' 56 8)).write64 p v
  simp only [← write64_commute_patch _ p (q + 0#64) v _ h0,
    ← write64_commute_patch _ p (q + 1#64) v _ h1,
    ← write64_commute_patch _ p (q + 2#64) v _ h2,
    ← write64_commute_patch _ p (q + 3#64) v _ h3,
    ← write64_commute_patch _ p (q + 4#64) v _ h4,
    ← write64_commute_patch _ p (q + 5#64) v _ h5,
    ← write64_commute_patch _ p (q + 6#64) v _ h6,
    ← write64_commute_patch _ p (q + 7#64) v _ h7]

/-- A disjoint eight-byte peer output leaves the input value unchanged. -/
theorem read64_write64_disjoint (m : Memory) (p q : BitVec 64) (v : BitVec 64)
    (apart : ∀ i j : Fin 8, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val) :
    (m.write64 q v).read64 p = m.read64 p := by
  have h0 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 0#64 := by
    intro j
    simpa using apart j 0
  have h1 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 1#64 := by
    intro j
    simpa using apart j 1
  have h2 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 2#64 := by
    intro j
    simpa using apart j 2
  have h3 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 3#64 := by
    intro j
    simpa using apart j 3
  have h4 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 4#64 := by
    intro j
    simpa using apart j 4
  have h5 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 5#64 := by
    intro j
    simpa using apart j 5
  have h6 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 6#64 := by
    intro j
    simpa using apart j 6
  have h7 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 7#64 := by
    intro j
    simpa using apart j 7
  simp only [Memory.write64, read64_patch _ p (q + 0#64) _ h0,
    read64_patch _ p (q + 1#64) _ h1,
    read64_patch _ p (q + 2#64) _ h2,
    read64_patch _ p (q + 3#64) _ h3,
    read64_patch _ p (q + 4#64) _ h4,
    read64_patch _ p (q + 5#64) _ h5,
    read64_patch _ p (q + 6#64) _ h6,
    read64_patch _ p (q + 7#64) _ h7]

/-- Any finite schedule of peer stores outside the output can be moved
across the leaf's output write without changing memory. -/
theorem writes_commute (m : Memory) (p : BitVec 64) (v : BitVec 64)
    (writes : List (BitVec 64 × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i : Fin 8, w.1 ≠ p + BitVec.ofNat 64 i.val) :
    (applyWrites m writes).write64 p v = applyWrites (m.write64 p v) writes := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have first : ∀ i : Fin 8, w.1 ≠ p + BitVec.ofNat 64 i.val := apart w (by simp)
    have rest : ∀ z ∈ tail, ∀ i : Fin 8, z.1 ≠ p + BitVec.ofNat 64 i.val :=
      fun z member => apart z (by simp [member])
    change (applyWrites (m.write8 w.1 w.2) tail).write64 p v =
      applyWrites ((m.write64 p v).write8 w.1 w.2) tail
    rw [ih _ rest, write64_commute_patch m p w.1 v w.2 first]

/-- Any finite schedule of stores outside the input preserves its value. -/
theorem read64_writes_disjoint (m : Memory) (p : BitVec 64)
    (writes : List (BitVec 64 × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1) :
    (applyWrites m writes).read64 p = m.read64 p := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have first : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1 := apart w (by simp)
    have rest : ∀ z ∈ tail, ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ z.1 :=
      fun z member => apart z (by simp [member])
    change (applyWrites (m.write8 w.1 w.2) tail).read64 p = m.read64 p
    rw [ih _ rest, read64_patch m p w.1 w.2 first]

end Libp2p.VarintLength.ARM64
