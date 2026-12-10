import Proofs.VarintPutARM64

namespace Libp2p.VarintPut.ARM64
open Arm64

/- Locality lemmas reused from the pinned varint-length concurrency proof. -/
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

/-- A disjoint peer byte commutes with both zero-fill words. -/
theorem clear_words_commute (m : Memory) (p a : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 16, a ≠ p + BitVec.ofNat 64 i.val) :
    ((m.write8 a b).write64 p 0).write64 (p + 8#64) 0 =
      ((m.write64 p 0).write64 (p + 8#64) 0).write8 a b := by
  have first : ∀ i : Fin 8, a ≠ p + BitVec.ofNat 64 i.val := by
    intro i
    exact apart ⟨i.val, by omega⟩
  have second : ∀ i : Fin 8, a ≠ p + 8#64 + BitVec.ofNat 64 i.val := by
    intro i
    have h := apart ⟨8 + i.val, by omega⟩
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
  rw [write64_commute_patch m p a 0 b first,
    write64_commute_patch (m.write64 p 0) (p + 8#64) a 0 b second]

/-- A peer store changes only memory, preserving the architectural state. -/
def patchState (s : State) (a : BitVec 64) (b : BitVec 8) : State :=
  s.setMem (s.mem.write8 a b)

/-- The actual pair-store instruction commutes with a peer outside its 16 bytes. -/
theorem eval_zero_output_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (first : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (apart : ∀ i : Fin 16, a ≠ s.readReg64 .x1 + 8 + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) s) a b := by
  have first' : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x1 + 8) 8 = true := by
    change (s.mem.write8 a b).canWrite (s.readReg64 .x1 + 8) 8 = true
    simpa [Memory.canWrite, write8_allPerm] using first
  have second' : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x1 + 8 + 8#64) 8 = true := by
    change (s.mem.write8 a b).canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true
    simpa [Memory.canWrite, write8_allPerm] using second
  rw [eval_zero_output base _ first' second', eval_zero_output base s first second]
  change ((s.setMem (((s.mem.write8 a b).write64 (s.readReg64 .x1 + 8) 0).write64
    (s.readReg64 .x1 + 8 + 8#64) 0)).advancePC) = _
  rw [clear_words_commute s.mem (s.readReg64 .x1 + 8) a b apart]
  rfl

/-- Each actual cursor byte store commutes with a disjoint peer write. -/
theorem eval_store_byte_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (source : Reg) (writable : s.mem.canWrite (s.readReg64 .x3) 1 = true)
    (apart : a ≠ s.readReg64 .x3) :
    (program base).evalInst (.str .B8 source (.PostIndex .x3 1)) (patchState s a b) =
      patchState ((program base).evalInst (.str .B8 source (.PostIndex .x3 1)) s) a b := by
  have writable' : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x3) 1 = true := by
    change (s.mem.write8 a b).canWrite (s.readReg64 .x3) 1 = true
    simpa [Memory.canWrite, write8_allPerm] using writable
  rw [eval_store_byte base _ source writable', eval_store_byte base s source writable]
  change (((s.setMem ((s.mem.write8 a b).write8 (s.readReg64 .x3)
      ((s.readReg64 source).truncate 8))).writeReg64 .x3 _).advancePC) = _
  rw [write8_commute s.mem a (s.readReg64 .x3) b _ apart]
  rfl

/-- The final length-word store commutes with a disjoint peer write. -/
theorem eval_store_length_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (writable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (apart : ∀ i : Fin 8, a ≠ s.readReg64 .x1 + 0#64 + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) s) a b := by
  have writable' : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x1 + 0#64) 8 = true := by
    change (s.mem.write8 a b).canWrite (s.readReg64 .x1 + 0#64) 8 = true
    simpa [Memory.canWrite, write8_allPerm] using writable
  rw [eval_store_length base _ writable', eval_store_length base s writable]
  change ((s.setMem ((s.mem.write8 a b).write64 (s.readReg64 .x1 + 0#64) (s.readReg64 .x3))).advancePC) = _
  rw [write64_commute_patch s.mem (s.readReg64 .x1 + 0#64) a (s.readReg64 .x3) b apart]
  rfl

/-- Record the exact data footprint of each actual instruction. -/
abbrev Access := BitVec 64 × Option (BitVec 64 × Nat)

def observe (s : State) (inst : Instr) : Access :=
  (s.pc, match inst with
    | .ldr _ _ _ _ mode => some ((evalAddrMode s mode).1, 8)
    | .stp _ _ _ mode => some ((evalAddrMode s mode).1, 16)
    | .str .B8 _ mode => some ((evalAddrMode s mode).1, 1)
    | .str .X64 _ mode => some ((evalAddrMode s mode).1, 8)
    | _ => none)

def accessGranted (s : State) (inst : Instr) : Prop :=
  match inst with
  | .ldr _ _ _ _ mode => s.mem.canRead (evalAddrMode s mode).1 8 = true
  | .stp _ _ _ mode => s.mem.canWrite (evalAddrMode s mode).1 8 = true ∧
      s.mem.canWrite ((evalAddrMode s mode).1 + 8#64) 8 = true
  | .str .B8 _ mode => s.mem.canWrite (evalAddrMode s mode).1 1 = true
  | .str .X64 _ mode => s.mem.canWrite (evalAddrMode s mode).1 8 = true
  | _ => True

inductive ObservedStep (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions) (grant : accessGranted s i) :
      ObservedStep p s (p.evalInst i s) (observe s i)

inductive Retires (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires p [] s s
  | next {event trace initial after final} : ObservedStep p initial after event →
      Retires p trace after final → Retires p (event :: trace) initial final

/-- Peer writes are disjoint from the remaining instruction and data footprints. -/
inductive Interleaves (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves p [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p trace after final → Interleaves p (event :: trace) initial final
  | peer {trace initial final} (a : BitVec 64) (b : BitVec 8)
      (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
      (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a) :
      Interleaves p trace (patchState initial a b) final → Interleaves p trace initial final

end Libp2p.VarintPut.ARM64
