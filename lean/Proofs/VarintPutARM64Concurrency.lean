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

theorem patch_setPC (s : State) (a pc : BitVec 64) (b : BitVec 8) :
    (patchState s a b).setPC pc = patchState (s.setPC pc) a b := rfl

set_option maxRecDepth 4096 in
/-- Every instruction commutes with a peer outside its exact footprint. -/
theorem exec_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ p n, (observe s inst).2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a) :
    (program base).evalInst inst (patchState s a b) = patchState ((program base).evalInst inst s) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have readable : s.mem.canRead (s.readReg64 .x0) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    have separate : ∀ i : Fin 8, s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ a := by
      intro i
      exact apart (s.readReg64 .x0) 8 (by simp [observe, evalAddrMode]) i.val i.isLt
    have readablePatch : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x0) 8 = true := by
      change (s.mem.write8 a b).canRead (s.readReg64 .x0) 8 = true
      rw [canRead_patch _ _ _ _ separate]
      exact readable
    rw [eval_load_input _ _ readablePatch, eval_load_input _ _ readable]
    have same := read64_patch s.mem (s.readReg64 .x0) a b separate
    change ((s.setMem (s.mem.write8 a b)).writeReg64 .x2 ((s.mem.write8 a b).read64 (s.readReg64 .x0))).advancePC = _
    rw [same]
    rfl
  · have grants : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true ∧ s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true := by
      simpa [accessGranted, evalAddrMode] using grant
    have separate : ∀ i : Fin 16, a ≠ s.readReg64 .x1 + 8 + BitVec.ofNat 64 i.val := by
      intro i eq
      have h := apart (s.readReg64 .x1 + 8) 16 (by simp [observe, evalAddrMode]) i.val i.isLt
      exact h eq.symm
    exact eval_zero_output_patch base s a b grants.1 grants.2 separate
  · rfl
  · rfl
  · change (if !s.pstate.c then (patchState s a b).setPC (s.pc + 20) else (patchState s a b).advancePC) = _
    change (if !s.pstate.c then (patchState s a b).setPC (s.pc + 20) else (patchState s a b).advancePC) =
      patchState (if !s.pstate.c then s.setPC (s.pc + 20) else s.advancePC) a b
    split <;> rfl
  · rfl
  · have writable : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa [accessGranted, evalAddrMode] using grant
    have separate : a ≠ s.readReg64 .x3 := by
      intro eq
      have h := apart (s.readReg64 .x3) 1 (by simp [observe, evalAddrMode]) 0 (by omega)
      exact h (by simpa using eq.symm)
    exact eval_store_byte_patch base s a b .x0 writable separate
  · rfl
  · change (patchState s a b).setPC (s.pc + 0xffffffffffffffec#64) =
      patchState (s.setPC (s.pc + 0xffffffffffffffec#64)) a b
    exact patch_setPC s a _ b
  · have writable : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa [accessGranted, evalAddrMode] using grant
    have separate : a ≠ s.readReg64 .x3 := by
      intro eq
      have h := apart (s.readReg64 .x3) 1 (by simp [observe, evalAddrMode]) 0 (by omega)
      exact h (by simpa using eq.symm)
    exact eval_store_byte_patch base s a b .x2 writable separate
  · rfl
  · rfl
  · have writable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    have separate : ∀ i : Fin 8, a ≠ s.readReg64 .x1 + 0#64 + BitVec.ofNat 64 i.val := by
      intro i eq
      have h := apart (s.readReg64 .x1 + 0#64) 8 (by simp [observe, evalAddrMode]) i.val i.isLt
      exact h eq.symm
    exact eval_store_length_patch base s a b writable separate
  · rfl
  · rfl

/-- A peer write leaves the next instruction's read/write grants valid. -/
theorem grant_patch (s : State) (a : BitVec 64) (b : BitVec 8) (inst : Instr)
    (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ p n, (observe s inst).2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a) :
    accessGranted (patchState s a b) inst := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have separate : ∀ i : Fin 8, s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ a := by
      intro i
      exact apart (s.readReg64 .x0) 8 (by simp [observe, evalAddrMode]) i.val i.isLt
    have accessible : (s.mem.write8 a b).canRead (s.readReg64 .x0) 8 = true := by
      rw [canRead_patch _ _ _ _ separate]
      simpa [accessGranted, evalAddrMode] using grant
    change (s.mem.write8 a b).canRead (s.readReg64 .x0 + 0) 8 = true
    simpa using accessible
  all_goals try trivial
  all_goals simpa [accessGranted, evalAddrMode, patchState, State.setMem, State.readReg64, Memory.canWrite, write8_allPerm] using grant

def applyStateWrites (s : State) (writes : List (BitVec 64 × BitVec 8)) : State :=
  writes.foldl (fun state write => patchState state write.1 write.2) s

theorem observed_patch {base : BitVec 64} {s t : State} {event : Access}
    (step : ObservedStep (program base) s t event) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p n, event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a) :
    ObservedStep (program base) (patchState s a b) (patchState t a b) event := by
  cases step with
  | exec running fetched leaf grant =>
    have stable : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a := code
    have fetchedPatch : (program base).fetchMem (patchState s a b).mem (patchState s a b).pc = some _ :=
      (fetch_patch base s a b stable).trans fetched
    have allowed := grant_patch s a b _ leaf grant data
    have commute := exec_patch base s a b _ leaf grant data
    rw [← commute]
    change ObservedStep (program base) (patchState s a b)
      ((program base).evalInst _ (patchState s a b)) (observe (patchState s a b) _)
    exact .exec running fetchedPatch leaf allowed

/-- Every peer byte store outside the fetched code and data footprint can be
moved across the full actual fetched execution, preserving its trace. -/
theorem retires_patch {base : BitVec 64} {s t : State} {trace : List Access}
    (run : Retires (program base) trace s t) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a) :
    Retires (program base) trace (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (observed_patch one a b (code _ (by simp)) (data _ (by simp)))
      (ih (fun event member => code event (by simp [member]))
        (fun event member => data event (by simp [member])))

theorem Retires.toInterleaves {p : Program} {s t : State} {trace : List Access}
    (run : Retires p trace s t) : Interleaves p trace s t := by
  induction run with
  | done => exact .done _
  | next one rest ih => exact .cpu one ih

/-- Insert a disjoint peer store at any chosen instruction boundary in the
actual fetched execution; all subsequent accesses and observations agree. -/
theorem retires_insert_peer {base : BitVec 64} {s mid t : State} {before after : List Access}
    (frontRun : Retires (program base) before s mid) (tailRun : Retires (program base) after mid t)
    (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ after, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ after, ∀ p n, event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a) :
    Interleaves (program base) (before ++ after) s (patchState t a b) := by
  induction frontRun with
  | done =>
    exact .peer a b code data (retires_patch tailRun a b code data).toInterleaves
  | next one rest ih => exact .cpu one (ih tailRun)

theorem applyStateWrites_append (s : State) (left right : List (BitVec 64 × BitVec 8)) :
    applyStateWrites s (left ++ right) = applyStateWrites (applyStateWrites s left) right := by
  simp [applyStateWrites, List.foldl_append]

theorem retires_patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1) :
    Retires (program base) events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    change Retires (program base) events (applyStateWrites (patchState s w.1 w.2) tail)
      (applyStateWrites (patchState t w.1 w.2) tail)
    apply ih (retires_patch run w.1 w.2 (code w (by simp)) (data w (by simp)))
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])

theorem peers_before {base : BitVec 64} {s t : State} {events : List Access}
    (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1)
    (run : Interleaves (program base) events (applyStateWrites s writes) t) :
    Interleaves (program base) events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih =>
    apply Interleaves.peer w.1 w.2 (code w (by simp)) (data w (by simp))
    apply ih
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])
    · exact run

/-- Every finite selection of peer writes at instruction boundaries is
realized by actual fetched CPU steps with the same observations. -/
theorem retires_schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1) :
    Interleaves (program base) events s (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => simp at size
      | cons first tail =>
        have tailNil : tail = [] := by
          cases tail with
          | nil => rfl
          | cons x xs => simp at size
        subst tail
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        apply peers_before first
        · intro w member event impossible; cases impossible
        · intro w member event impossible; cases impossible
        · exact .done _
  | cons event rest ih =>
    cases run with
    | next one tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = rest.length + 1 := by simpa using size
        have firstCode : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member; apply code w; simp [member]
        have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ p n, e.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1 := by
          intro w member; apply data w; simp [member]
        have laterCode : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member e eMember; apply code w <;> simp [member, eMember]
        have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ p n, e.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1 := by
          intro w member e eMember; apply data w <;> simp [member, eMember]
        have replay := retires_patches (Retires.next one tail) first firstCode firstData
        cases replay with
        | next firstStep restSteps =>
          have scheduled := ih restSteps later laterSize laterCode laterData
          have all := Interleaves.cpu firstStep scheduled
          have combined := peers_before first firstCode firstData all
          simpa [List.flatten_cons, applyStateWrites_append] using combined

/-- A fetched instruction or peer store must precede the first visit to the return PC. -/
inductive FirstReturnSchedule (p : Program) (stop : BitVec 64) : List Access → State → State → Prop
  | done (s : State) (returned : s.pc = stop) : FirstReturnSchedule p stop [] s s
  | cpu {event trace initial after final} (beforeReturn : initial.pc ≠ stop)
      (step : ObservedStep p initial after event)
      (rest : FirstReturnSchedule p stop trace after final) :
      FirstReturnSchedule p stop (event :: trace) initial final
  | peer {trace initial final} (a : BitVec 64) (b : BitVec 8) (beforeReturn : initial.pc ≠ stop)
      (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
      (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a)
      (rest : FirstReturnSchedule p stop trace (patchState initial a b) final) :
      FirstReturnSchedule p stop trace initial final

theorem FirstReturnSchedule.peers_before {p : Program} {stop : BitVec 64} {s t : State}
    {events : List Access} (writes : List (BitVec 64 × BitVec 8)) (beforeReturn : s.pc ≠ stop)
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n,
      event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1)
    (run : FirstReturnSchedule p stop events (applyStateWrites s writes) t) :
    FirstReturnSchedule p stop events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih =>
    apply FirstReturnSchedule.peer w.1 w.2 beforeReturn (code w (by simp)) (data w (by simp))
    exact ih beforeReturn (by intro v hv; exact code v (by simp [hv]))
      (by intro v hv; exact data v (by simp [hv])) run

theorem applyStateWrites_pc (s : State) (writes : List (BitVec 64 × BitVec 8)) :
    (applyStateWrites s writes).pc = s.pc := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih (patchState s w.1 w.2)

theorem applyStateWrites_readReg64 (s : State) (writes : List (BitVec 64 × BitVec 8)) (r : Reg) :
    (applyStateWrites s writes).readReg64 r = s.readReg64 r := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih (patchState s w.1 w.2)

theorem applyStateWrites_sp (s : State) (writes : List (BitVec 64 × BitVec 8)) :
    (applyStateWrites s writes).sp = s.sp := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih (patchState s w.1 w.2)

theorem applyStateWrites_status (s : State) (writes : List (BitVec 64 × BitVec 8)) :
    (applyStateWrites s writes).status = s.status := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih (patchState s w.1 w.2)

theorem applyStateWrites_read8 (s : State) (writes : List (BitVec 64 × BitVec 8)) (address : BitVec 64)
    (apart : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.read8 address = s.mem.read8 address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.read8 address = s.mem.read8 address
    rw [ih (patchState s w.1 w.2) (by intro v hv; exact apart v (by simp [hv]))]
    simp [patchState, State.setMem, Memory.read8, Memory.write8, apart w (by simp)]

theorem retires_schedule_first_return {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) (stop : BitVec 64) (returned : t.pc = stop)
    (outside : ∀ event ∈ events, event.1 ≠ stop)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = events.length)
    (code : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1) :
    FirstReturnSchedule (program base) stop events s (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => exact .done _ returned
      | cons _ _ => simp at size
  | cons event rest ih =>
    cases run with
    | next one tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = rest.length := by simpa using size
        have firstCode : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member; apply code w; simp [member]
        have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ p n, e.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1 := by
          intro w member; apply data w; simp [member]
        have laterCode : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member e eMember; apply code w <;> simp [member, eMember]
        have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ p n, e.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1 := by
          intro w member e eMember; apply data w <;> simp [member, eMember]
        have headPC : s.pc ≠ stop := by
          have h := outside event (by simp)
          cases one
          exact h
        have tailOutside : ∀ e ∈ rest, e.1 ≠ stop := by
          intro e he
          exact outside e (by simp [he])
        have replay := retires_patches (Retires.next one tail) first firstCode firstData
        cases replay with
        | next firstStep restSteps =>
          have scheduled := ih restSteps (by simpa [applyStateWrites_pc] using returned)
            tailOutside later laterSize laterCode laterData
          have all := FirstReturnSchedule.cpu (by simpa [applyStateWrites_pc] using headPC) firstStep scheduled
          have combined := FirstReturnSchedule.peers_before first headPC firstCode firstData all
          simpa [List.flatten_cons, applyStateWrites_append] using combined

/-- Lift a decoded, granted image site to an observed retirement event. -/
theorem observedAt {base : BitVec 64} {s : State} (i : Fin image.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (address : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s (instructions[i.val]'(by exact i.isLt))) :
    ObservedStep (program base) s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s)
      (observe s (instructions[i.val]'(by exact i.isLt))) := by
  apply ObservedStep.exec running
  · rw [address]
    exact fetch_instruction loaded i
  · exact List.getElem_mem (by exact i.isLt)
  · exact grant

def TraceFootprint (base : BitVec 64) (data : BitVec 64 → Prop) (trace : List Access) : Prop :=
  ∀ e ∈ trace, (∃ i, i + 4 ≤ 60 ∧ e.1 = base + BitVec.ofNat 64 i) ∧
    ∀ a n, e.2 = some (a, n) → ∀ j, j < n → data (a + BitVec.ofNat 64 j)

def InBuffer (p : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ i, i < n ∧ a = p + BitVec.ofNat 64 i

theorem TraceFootprint.append {base : BitVec 64} {data : BitVec 64 → Prop} {xs ys : List Access}
    (first : TraceFootprint base data xs) (rest : TraceFootprint base data ys) :
    TraceFootprint base data (xs ++ ys) := by
  intro e h
  rw [List.mem_append] at h
  exact h.elim (first e) (rest e)

def setupEvents (base input out : BitVec 64) : List Access :=
  [(base, some (input, 8)), (base + 4, some (out + 8, 16)), (base + 8, none)]

def continuedEvents (base cursor : BitVec 64) : List Access :=
  [(base + 12, none), (base + 16, none), (base + 20, none),
   (base + 24, some (cursor, 1)), (base + 28, none), (base + 32, none)]

def terminalEvents (base cursor out : BitVec 64) : List Access :=
  [(base + 12, none), (base + 16, none), (base + 36, some (cursor, 1)),
   (base + 40, none), (base + 44, none), (base + 48, some (out, 8)),
   (base + 52, none), (base + 56, none)]

def loopEvents (base : BitVec 64) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → List Access
  | 0, _, cursor, out => terminalEvents base cursor out
  | fuel + 1, value, cursor, out =>
    if value.toNat < 128 then terminalEvents base cursor out
    else continuedEvents base cursor ++ loopEvents base fuel (value >>> 7) (cursor + 1) out

def publicEvents (base input out value : BitVec 64) : List Access :=
  setupEvents base input out ++ loopEvents base 9 value (out + 8) out

theorem enter_retires (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (loadedAfter : HasImage base ((s.mem.write64 (s.readReg64 .x1 + 8) 0).write64
      (s.readReg64 .x1 + 8 + 8#64) 0))
    {data : BitVec 64 → Prop}
    (inputData : ∀ i, i < 8 → data (s.readReg64 .x0 + BitVec.ofNat 64 i))
    (clearData : ∀ i, i < 16 → data (s.readReg64 .x1 + 8#64 + BitVec.ofNat 64 i)) :
    ∃ trace, trace.length = 3 ∧ Retires (program base) trace s (enter base s) ∧ TraceFootprint base data trace ∧ trace = setupEvents base (s.readReg64 .x0) (s.readReg64 .x1) := by
  let one := (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s
  let two := (program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) one
  let three := (program base).evalInst (.addSubImm .W64 .ADD .x3 .x1 8 false) two
  have oneEq : one = (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC :=
    eval_load_input base s readable
  have onePC : one.pc = base + 4#64 := by
    rw [oneEq]
    change s.pc + 4#64 = _
    rw [entry]
  have oneMem : one.mem = s.mem := by rw [oneEq]; rfl
  have oneRun : one.status = .Running := by rw [oneEq]; exact running
  have oneOutput : one.readReg64 .x1 = s.readReg64 .x1 := by
    rw [oneEq]
    rfl
  have firstGrant : one.mem.canWrite (one.readReg64 .x1 + 8) 8 = true := by rwa [oneMem, oneOutput]
  have secondGrant : one.mem.canWrite (one.readReg64 .x1 + 8 + 8#64) 8 = true := by rwa [oneMem, oneOutput]
  have twoEq := eval_zero_output base one firstGrant secondGrant
  have twoPC : two.pc = base + 8#64 := by
    change ((program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) one).pc = _
    rw [twoEq]
    change one.pc + 4#64 = _
    rw [onePC, BitVec.add_assoc]
    rfl
  have twoMem : two.mem = (s.mem.write64 (s.readReg64 .x1 + 8) 0).write64 (s.readReg64 .x1 + 8 + 8#64) 0 := by
    change ((program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) one).mem = _
    rw [twoEq]
    change (one.mem.write64 (one.readReg64 .x1 + 8) 0).write64 (one.readReg64 .x1 + 8 + 8#64) 0 = _
    rw [oneMem, oneOutput]
  have twoRun : two.status = .Running := by
    change ((program base).evalInst (.stp .W64 .xzr .xzr (.Offset .x1 8)) one).status = _
    rw [twoEq]
    exact oneRun
  have step0 : ObservedStep (program base) s one (observe s (.ldr .W64 .X64 false .x2 (.Offset .x0 0))) := by
    apply observedAt ⟨0, by decide⟩ loaded running (by simpa using entry)
    simpa [instructions, accessGranted, evalAddrMode] using readable
  have step1 : ObservedStep (program base) one two (observe one (.stp .W64 .xzr .xzr (.Offset .x1 8))) := by
    apply observedAt ⟨1, by decide⟩ (by rwa [oneMem]) oneRun (by simpa using onePC)
    simpa [instructions, accessGranted, evalAddrMode] using And.intro firstGrant secondGrant
  have step2 : ObservedStep (program base) two three (observe two (.addSubImm .W64 .ADD .x3 .x1 8 false)) := by
    apply observedAt ⟨2, by decide⟩ (by rwa [twoMem]) twoRun (by simpa using twoPC)
    trivial
  change ∃ trace, trace.length = 3 ∧ Retires (program base) trace s three ∧ TraceFootprint base data trace ∧ trace = setupEvents base (s.readReg64 .x0) (s.readReg64 .x1)
  refine ⟨_, rfl, .next step0 (.next step1 (.next step2 (.done _))), ?_, ?_⟩
  · intro event membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl
    · refine ⟨⟨0, by decide, by simpa [observe] using entry⟩, ?_⟩
      intro a n h j hj
      simp [observe, evalAddrMode] at h
      obtain ⟨rfl, rfl⟩ := h
      exact inputData j hj
    · refine ⟨⟨4, by decide, onePC⟩, ?_⟩
      intro a n h j hj
      simp [observe, evalAddrMode] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [oneOutput] using clearData j hj
    · refine ⟨⟨8, by decide, twoPC⟩, ?_⟩
      simp [observe]
  · simp [observe, evalAddrMode, setupEvents, entry, onePC, twoPC, oneOutput]

theorem iteration_retires (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (head : s.pc = base + 12#64)
    (more : 128 ≤ (s.readReg64 .x2).toNat)
    (writable : s.mem.canWrite (s.readReg64 .x3) 1 = true)
    (apart : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j)
    {data : BitVec 64 → Prop} (byteData : data (s.readReg64 .x3)) :
    ∃ trace, trace.length = 6 ∧ Retires (program base) trace s (iteration base s) ∧ TraceFootprint base data trace ∧ trace = continuedEvents base (s.readReg64 .x3) := by
  let p := program base
  let a := p.evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s
  let b := p.evalInst (.bCond .CC 20) a
  let c := p.evalInst (.logicalImm .W64 .ORR .x0 .x2 128) b
  let d := p.evalInst (.str .B8 .x0 (.PostIndex .x3 1)) c
  let e := p.evalInst (.bitfield .W64 .UBFM .x2 .x2 7 63) d
  let f := p.evalInst (.b (-20)) e
  have aEq : a = (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := eval_compare_value base s
  have bEq : b = a.advancePC := by
    change (program base).evalInst (.bCond .CC 20) a = _
    rw [eval_branch_low _ _ (s.readReg64 .x2) (by rw [aEq]; rfl)]
    simp [show ¬ (s.readReg64 .x2).toNat < 128 by omega]
  have cEq : c = (b.writeReg64 .x0 (b.readReg64 .x2 ||| 128)).advancePC := eval_continuation_bit base b
  have aPC : a.pc = base + 16#64 := by rw [aEq]; change s.pc + 4#64 = _; rw [head, BitVec.add_assoc]; rfl
  have bPC : b.pc = base + 20#64 := by rw [bEq]; change a.pc + 4#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have cPC : c.pc = base + 24#64 := by rw [cEq]; change b.pc + 4#64 = _; rw [bPC, BitVec.add_assoc]; rfl
  have aMem : a.mem = s.mem := by rw [aEq]; rfl
  have bMem : b.mem = s.mem := by rw [bEq]; exact aMem
  have cMem : c.mem = s.mem := by rw [cEq]; exact bMem
  have aRun : a.status = .Running := by rw [aEq]; exact running
  have bRun : b.status = .Running := by rw [bEq]; exact aRun
  have cRun : c.status = .Running := by rw [cEq]; exact bRun
  have cCursor : c.readReg64 .x3 = s.readReg64 .x3 := by rw [cEq, bEq, aEq]; rfl
  have cWritable : c.mem.canWrite (c.readReg64 .x3) 1 = true := by rwa [cMem, cCursor]
  have dEq : d = ((c.setMem (c.mem.write8 (c.readReg64 .x3)
      ((c.readReg64 .x0).truncate 8))).writeReg64 .x3 (c.readReg64 .x3 + 1)).advancePC :=
    eval_store_byte base c .x0 cWritable
  have dPC : d.pc = base + 28#64 := by rw [dEq]; change c.pc + 4#64 = _; rw [cPC, BitVec.add_assoc]; rfl
  have dMem : d.mem = s.mem.write8 (s.readReg64 .x3) ((c.readReg64 .x0).truncate 8) := by
    rw [dEq]; change c.mem.write8 (c.readReg64 .x3) _ = _; rw [cMem, cCursor]
  have dRun : d.status = .Running := by rw [dEq]; exact cRun
  have dLoaded : HasImage base d.mem := by rw [dMem]; exact preserve_image_byte loaded apart _
  have eEq : e = (d.writeReg64 .x2 (d.readReg64 .x2 >>> 7)).advancePC := eval_shift_value base d
  have ePC : e.pc = base + 32#64 := by rw [eEq]; change d.pc + 4#64 = _; rw [dPC, BitVec.add_assoc]; rfl
  have eMem : e.mem = d.mem := by rw [eEq]; rfl
  have eRun : e.status = .Running := by rw [eEq]; exact dRun
  have s0 : ObservedStep p s a (observe s (.addSubImm .W64 .SUBS .xzr .x2 128 false)) := by
    apply observedAt ⟨3, by decide⟩ loaded running (by simpa using head)
    trivial
  have s1 : ObservedStep p a b (observe a (.bCond .CC 20)) := by
    apply observedAt ⟨4, by decide⟩ (by rwa [aMem]) aRun (by simpa using aPC)
    trivial
  have s2 : ObservedStep p b c (observe b (.logicalImm .W64 .ORR .x0 .x2 128)) := by
    apply observedAt ⟨5, by decide⟩ (by rwa [bMem]) bRun (by simpa using bPC)
    trivial
  have s3 : ObservedStep p c d (observe c (.str .B8 .x0 (.PostIndex .x3 1))) := by
    apply observedAt ⟨6, by decide⟩ (by rwa [cMem]) cRun (by simpa using cPC)
    simpa [instructions, accessGranted, evalAddrMode] using cWritable
  have s4 : ObservedStep p d e (observe d (.bitfield .W64 .UBFM .x2 .x2 7 63)) := by
    apply observedAt ⟨7, by decide⟩ dLoaded dRun (by simpa using dPC)
    trivial
  have s5 : ObservedStep p e f (observe e (.b (-20))) := by
    apply observedAt ⟨8, by decide⟩ (by rwa [eMem]) eRun (by simpa using ePC)
    trivial
  change ∃ trace, trace.length = 6 ∧ Retires p trace s f ∧ TraceFootprint base data trace ∧ trace = continuedEvents base (s.readReg64 .x3)
  refine ⟨_, rfl, .next s0 (.next s1 (.next s2 (.next s3 (.next s4 (.next s5 (.done _)))))), ?_, ?_⟩
  · intro event membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨12, by decide, head⟩, ?_⟩
      simp [observe]
    · refine ⟨⟨16, by decide, aPC⟩, ?_⟩
      simp [observe]
    · refine ⟨⟨20, by decide, bPC⟩, ?_⟩
      simp [observe]
    · refine ⟨⟨24, by decide, cPC⟩, ?_⟩
      intro a n h j hj
      simp [observe, evalAddrMode] at h
      obtain ⟨rfl, rfl⟩ := h
      have zero : j = 0 := by omega
      simpa [zero, cCursor] using byteData
    · refine ⟨⟨28, by decide, dPC⟩, ?_⟩
      simp [observe]
    · refine ⟨⟨32, by decide, ePC⟩, ?_⟩
      simp [observe]
  · simp [observe, evalAddrMode, continuedEvents, head, aPC, bPC, cPC, dPC, ePC, cCursor]

set_option maxHeartbeats 1000000 in
theorem finish_retires (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (head : s.pc = base + 12#64) (last : (s.readReg64 .x2).toNat < 128)
    (writableByte : s.mem.canWrite (s.readReg64 .x3) 1 = true)
    (writableLength : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (apartByte : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j)
    (apartLength : ∀ i, i < 8 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    {data : BitVec 64 → Prop} (byteData : data (s.readReg64 .x3))
    (lengthData : ∀ i, i < 8 → data (s.readReg64 .x1 + BitVec.ofNat 64 i)) :
    ∃ trace, trace.length = 8 ∧ Retires (program base) trace s (finish base s) ∧ TraceFootprint base data trace ∧ trace = terminalEvents base (s.readReg64 .x3) (s.readReg64 .x1) := by
  let p := program base
  let a := p.evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s
  let b := p.evalInst (.bCond .CC 20) a
  let c := p.evalInst (.str .B8 .x2 (.PostIndex .x3 1)) b
  let d := p.evalInst (.addSubShift .W64 .SUB .x3 .x3 .x1 .LSL 0) c
  let e := p.evalInst (.addSubImm .W64 .SUB .x3 .x3 8 false) d
  let f := p.evalInst (.str .X64 .x3 (.Offset .x1 0)) e
  let g := p.evalInst (.moveWide .W64 .MOVZ .x0 0 0) f
  let h := p.evalInst (.ret .lr) g
  have aEq : a = (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := eval_compare_value base s
  have bEq : b = a.setPC (a.pc + 20) := by
    change (program base).evalInst (.bCond .CC 20) a = _
    rw [eval_branch_low _ _ (s.readReg64 .x2) (by rw [aEq]; rfl)]
    simp [last]
  have aPC : a.pc = base + 16#64 := by rw [aEq]; change s.pc + 4#64 = _; rw [head, BitVec.add_assoc]; rfl
  have bPC : b.pc = base + 36#64 := by rw [bEq]; change a.pc + 20#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have aMem : a.mem = s.mem := by rw [aEq]; rfl
  have bMem : b.mem = s.mem := by rw [bEq]; exact aMem
  have aRun : a.status = .Running := by rw [aEq]; exact running
  have bRun : b.status = .Running := by rw [bEq]; exact aRun
  have bCursor : b.readReg64 .x3 = s.readReg64 .x3 := by rw [bEq, aEq]; rfl
  have bOutput : b.readReg64 .x1 = s.readReg64 .x1 := by rw [bEq, aEq]; rfl
  have bWritable : b.mem.canWrite (b.readReg64 .x3) 1 = true := by rwa [bMem, bCursor]
  have cEq : c = ((b.setMem (b.mem.write8 (b.readReg64 .x3)
      ((b.readReg64 .x2).truncate 8))).writeReg64 .x3 (b.readReg64 .x3 + 1)).advancePC :=
    eval_store_byte base b .x2 bWritable
  have cPC : c.pc = base + 40#64 := by rw [cEq]; change b.pc + 4#64 = _; rw [bPC, BitVec.add_assoc]; rfl
  have cMem : c.mem = s.mem.write8 (s.readReg64 .x3) ((b.readReg64 .x2).truncate 8) := by
    rw [cEq]; change b.mem.write8 (b.readReg64 .x3) _ = _; rw [bMem, bCursor]
  have cOutput : c.readReg64 .x1 = s.readReg64 .x1 := by rw [cEq]; exact bOutput
  have cRun : c.status = .Running := by rw [cEq]; exact bRun
  have cLoaded : HasImage base c.mem := by rw [cMem]; exact preserve_image_byte loaded apartByte _
  have dEq : d = (c.writeReg64 .x3 (c.readReg64 .x3 - c.readReg64 .x1)).advancePC := eval_sub_gpr base c
  have dPC : d.pc = base + 44#64 := by rw [dEq]; change c.pc + 4#64 = _; rw [cPC, BitVec.add_assoc]; rfl
  have dMem : d.mem = c.mem := by rw [dEq]; rfl
  have dOutput : d.readReg64 .x1 = s.readReg64 .x1 := by rw [dEq]; exact cOutput
  have dRun : d.status = .Running := by rw [dEq]; exact cRun
  have eEq : e = (d.writeReg64 .x3 (d.readReg64 .x3 - 8#64)).advancePC := eval_sub_eight base d
  have ePC : e.pc = base + 48#64 := by rw [eEq]; change d.pc + 4#64 = _; rw [dPC, BitVec.add_assoc]; rfl
  have eMem : e.mem = c.mem := by rw [eEq]; exact dMem
  have eOutput : e.readReg64 .x1 = s.readReg64 .x1 := by rw [eEq]; exact dOutput
  have eRun : e.status = .Running := by rw [eEq]; exact dRun
  have eWritable : e.mem.canWrite (e.readReg64 .x1 + 0#64) 8 = true := by
    rw [eMem, cMem, eOutput]
    simpa [Memory.canWrite, write8_allPerm] using writableLength
  have fEq : f = (e.setMem (e.mem.write64 (e.readReg64 .x1 + 0#64) (e.readReg64 .x3))).advancePC :=
    eval_store_length base e eWritable
  have fPC : f.pc = base + 52#64 := by rw [fEq]; change e.pc + 4#64 = _; rw [ePC, BitVec.add_assoc]; rfl
  have fMem : f.mem = c.mem.write64 (s.readReg64 .x1 + 0#64) (e.readReg64 .x3) := by
    rw [fEq]; change e.mem.write64 (e.readReg64 .x1 + 0#64) _ = _; rw [eMem, eOutput]
  have fRun : f.status = .Running := by rw [fEq]; exact eRun
  have fLoaded : HasImage base f.mem := by
    rw [fMem, BitVec.add_zero]
    exact preserve_image_word cLoaded apartLength _
  have gPC : g.pc = base + 56#64 := by change f.pc + 4#64 = _; rw [fPC, BitVec.add_assoc]; rfl
  have gMem : g.mem = f.mem := rfl
  have gRun : g.status = .Running := fRun
  have s0 : ObservedStep p s a (observe s (.addSubImm .W64 .SUBS .xzr .x2 128 false)) := by
    apply observedAt ⟨3, by decide⟩ loaded running (by simpa using head)
    trivial
  have s1 : ObservedStep p a b (observe a (.bCond .CC 20)) := by
    apply observedAt ⟨4, by decide⟩ (by rwa [aMem]) aRun (by simpa using aPC)
    trivial
  have s2 : ObservedStep p b c (observe b (.str .B8 .x2 (.PostIndex .x3 1))) := by
    apply observedAt ⟨9, by decide⟩ (by rwa [bMem]) bRun (by simpa using bPC)
    simpa [instructions, accessGranted, evalAddrMode] using bWritable
  have s3 : ObservedStep p c d (observe c (.addSubShift .W64 .SUB .x3 .x3 .x1 .LSL 0)) := by
    apply observedAt ⟨10, by decide⟩ cLoaded cRun (by simpa using cPC)
    trivial
  have s4 : ObservedStep p d e (observe d (.addSubImm .W64 .SUB .x3 .x3 8 false)) := by
    apply observedAt ⟨11, by decide⟩ (by rwa [dMem]) dRun (by simpa using dPC)
    trivial
  have s5 : ObservedStep p e f (observe e (.str .X64 .x3 (.Offset .x1 0))) := by
    apply observedAt ⟨12, by decide⟩ (by rwa [eMem]) eRun (by simpa using ePC)
    simpa [instructions, accessGranted, evalAddrMode] using eWritable
  have s6 : ObservedStep p f g (observe f (.moveWide .W64 .MOVZ .x0 0 0)) := by
    apply observedAt ⟨13, by decide⟩ fLoaded fRun (by simpa using fPC)
    trivial
  have s7 : ObservedStep p g h (observe g (.ret .lr)) := by
    apply observedAt ⟨14, by decide⟩ (by rwa [gMem]) gRun (by simpa using gPC)
    trivial
  change ∃ trace, trace.length = 8 ∧ Retires p trace s h ∧ TraceFootprint base data trace ∧ trace = terminalEvents base (s.readReg64 .x3) (s.readReg64 .x1)
  refine ⟨_, rfl, .next s0 (.next s1 (.next s2 (.next s3 (.next s4 (.next s5 (.next s6 (.next s7 (.done _)))))))), ?_, ?_⟩
  · intro event membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨12, by decide, head⟩, ?_⟩
      simp [observe]
    · refine ⟨⟨16, by decide, aPC⟩, ?_⟩
      simp [observe]
    · refine ⟨⟨36, by decide, bPC⟩, ?_⟩
      intro a n h j hj
      simp [observe, evalAddrMode] at h
      obtain ⟨rfl, rfl⟩ := h
      have zero : j = 0 := by omega
      simpa [zero, bCursor] using byteData
    · refine ⟨⟨40, by decide, cPC⟩, ?_⟩
      simp [observe]
    · refine ⟨⟨44, by decide, dPC⟩, ?_⟩
      simp [observe]
    · refine ⟨⟨48, by decide, ePC⟩, ?_⟩
      intro a n h j hj
      simp [observe, evalAddrMode] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [eOutput] using lengthData j hj
    · refine ⟨⟨52, by decide, fPC⟩, ?_⟩
      simp [observe]
    · refine ⟨⟨56, by decide, gPC⟩, ?_⟩
      simp [observe]
  · simp [observe, evalAddrMode, terminalEvents, head, aPC, bPC, cPC, dPC, ePC, fPC, gPC, bCursor, eOutput]

private theorem write8_canWrite (m : Memory) (p q : BitVec 64) (b : BitVec 8) (n : Nat) :
    (m.write8 p b).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, write8_allPerm]

theorem Retires.append {prog : Program} {s t u : State} {xs ys : List Access}
    (first : Retires prog xs s t) (second : Retires prog ys t u) : Retires prog (xs ++ ys) s u := by
  induction first with
  | done => exact second
  | next step rest ih => exact .next step (ih second)

set_option maxHeartbeats 1000000 in
theorem executeLoop_retires (base : BitVec 64) (fuel : Nat) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (head : s.pc = base + 12#64)
    (enough : ((s.readReg64 .x2) >>> (7 * fuel)).toNat < 128)
    (bytesWritable : ∀ i, i ≤ fuel → s.mem.canWrite (s.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (bytesApart : ∀ i, i ≤ fuel → ∀ j, j < 60 →
      s.readReg64 .x3 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (lengthApart : ∀ i, i < 8 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    {data : BitVec 64 → Prop}
    (bytesData : ∀ i, i ≤ fuel → data (s.readReg64 .x3 + BitVec.ofNat 64 i))
    (lengthData : ∀ i, i < 8 → data (s.readReg64 .x1 + BitVec.ofNat 64 i)) :
    ∃ trace, trace.length ≤ 6 * fuel + 8 ∧ Retires (program base) trace s (executeLoop base fuel s) ∧ TraceFootprint base data trace ∧
      trace = loopEvents base fuel (s.readReg64 .x2) (s.readReg64 .x3) (s.readReg64 .x1) := by
  induction fuel generalizing s with
  | zero =>
    have last : (s.readReg64 .x2).toNat < 128 := by simpa using enough
    have byte : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa using bytesWritable 0 (by omega)
    have apart : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j := by
      intro j hj
      simpa using bytesApart 0 (by omega) j hj
    obtain ⟨trace, len, run, footprint, events⟩ := finish_retires base s loaded running head last byte lengthWritable apart lengthApart (by simpa using bytesData 0 (by omega)) lengthData
    exact ⟨trace, by omega, run, footprint, events⟩
  | succ fuel ih =>
    by_cases last : (s.readReg64 .x2).toNat < 128
    · have byte : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa using bytesWritable 0 (by omega)
      have apart : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j := by
        intro j hj
        simpa using bytesApart 0 (by omega) j hj
      obtain ⟨trace, len, run, footprint, events⟩ := finish_retires base s loaded running head last byte lengthWritable apart lengthApart (by simpa using bytesData 0 (by omega)) lengthData
      exact ⟨trace, by omega, by simpa [executeLoop, last] using run, footprint, by simpa [loopEvents, last] using events⟩
    · have more : 128 ≤ (s.readReg64 .x2).toNat := by omega
      have byte : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa using bytesWritable 0 (by omega)
      have apart : ∀ j, j < 60 → s.readReg64 .x3 ≠ base + BitVec.ofNat 64 j := by
        intro j hj
        simpa using bytesApart 0 (by omega) j hj
      generalize hmid : iteration base s = mid
      have effect := iteration_effect base s more byte
      rw [hmid] at effect
      obtain ⟨mem, cursor, value, output, link, pc, stack, status⟩ := effect
      obtain ⟨firstTrace, firstLen, steps, firstFootprint, firstEvents⟩ := iteration_retires base s loaded running head more byte apart (by simpa using bytesData 0 (by omega))
      rw [hmid] at steps
      have loaded' : HasImage base mid.mem := by rw [mem]; exact preserve_image_byte loaded apart _
      have running' : mid.status = .Running := by rwa [status]
      have head' : mid.pc = base + 12#64 := by rwa [pc]
      have enough' : ((mid.readReg64 .x2) >>> (7 * fuel)).toNat < 128 := by
        rw [value, ← BitVec.shiftRight_add]
        simpa [Nat.mul_succ, Nat.add_comm] using enough
      have bytes' : ∀ i, i ≤ fuel → mid.mem.canWrite (mid.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true := by
        intro i hi
        rw [mem, cursor, write8_canWrite]
        have grant := bytesWritable (i + 1) (by omega)
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm] using grant
      have length' : mid.mem.canWrite (mid.readReg64 .x1 + 0#64) 8 = true := by
        rw [mem, output, write8_canWrite]
        exact lengthWritable
      have apart' : ∀ i, i ≤ fuel → ∀ j, j < 60 →
          mid.readReg64 .x3 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
        intro i hi j hj
        rw [cursor]
        have grant := bytesApart (i + 1) (by omega) j hj
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm] using grant
      have lengthApart' : ∀ i, i < 8 → ∀ j, j < 60 →
          mid.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
        simpa only [output] using lengthApart
      have bytesData' : ∀ i, i ≤ fuel → data (mid.readReg64 .x3 + BitVec.ofNat 64 i) := by
        intro i hi
        rw [cursor]
        have h := bytesData (i + 1) (by omega)
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm] using h
      have lengthData' : ∀ i, i < 8 → data (mid.readReg64 .x1 + BitVec.ofNat 64 i) := by
        simpa only [output] using lengthData
      obtain ⟨n, bound, rest, footprint, events⟩ := ih mid loaded' running' head' enough' bytes' length' apart' lengthApart' bytesData' lengthData'
      refine ⟨firstTrace ++ n, by simp only [List.length_append]; omega, ?_, firstFootprint.append footprint, ?_⟩
      · simp only [executeLoop, last, if_false, hmid]
        exact Retires.append steps rest
      · rw [loopEvents, if_neg last, firstEvents, events, value, cursor, output]

private theorem write64_canWrite (m : Memory) (p q : BitVec 64) (v : BitVec 64) (n : Nat) :
    (m.write64 p v).canWrite q n = m.canWrite q n := by
  simp only [Memory.write64, write8_canWrite]

theorem decoded_execution_retires (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (bytesWritable : ∀ i, i ≤ 9 →
      s.mem.canWrite (s.readReg64 .x1 + 8 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (apart : ∀ i, i < 24 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    ∃ trace, trace.length ≤ 65 ∧ Retires (program base) trace s (executeLoop base 9 (enter base s)) ∧
      TraceFootprint base (fun a => InBuffer (s.readReg64 .x0) 8 a ∨ InBuffer (s.readReg64 .x1) 24 a) trace ∧
      trace = publicEvents base (s.readReg64 .x0) (s.readReg64 .x1) (s.mem.read64 (s.readReg64 .x0)) := by
  generalize he : enter base s = entered
  have effect := enter_effect base s readable writeFirst writeSecond
  rw [he] at effect
  obtain ⟨mem, value, cursor, output, link, pc, stack, status⟩ := effect
  let data (a : BitVec 64) := InBuffer (s.readReg64 .x0) 8 a ∨ InBuffer (s.readReg64 .x1) 24 a
  have inputData (i : Nat) (hi : i < 8) : data (s.readReg64 .x0 + BitVec.ofNat 64 i) :=
    Or.inl ⟨i, hi, rfl⟩
  have outputData (i : Nat) (hi : i < 24) : data (s.readReg64 .x1 + BitVec.ofNat 64 i) :=
    Or.inr ⟨i, hi, rfl⟩
  have payloadData (i : Nat) (hi : i < 16) : data (s.readReg64 .x1 + 8#64 + BitVec.ofNat 64 i) := by
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using outputData (8 + i) (by omega)
  obtain ⟨firstTrace, firstLen, first, firstFootprint, firstEvents⟩ :=
    enter_retires base s loaded running entry readable writeFirst writeSecond
      (preserve_image_cleared loaded apart) inputData payloadData
  rw [he] at first
  have loaded' : HasImage base entered.mem := by rw [mem]; exact preserve_image_cleared loaded apart
  have running' : entered.status = .Running := by rwa [status]
  have head' : entered.pc = base + 12#64 := by rw [pc, entry]
  have enough : ((entered.readReg64 .x2) >>> (7 * 9)).toNat < 128 := by
    exact Libp2p.VarintPut.terminal_after_nine_shifts _
  have bytes' : ∀ i, i ≤ 9 → entered.mem.canWrite (entered.readReg64 .x3 + BitVec.ofNat 64 i) 1 = true := by
    intro i hi
    rw [mem, cursor, write64_canWrite, write64_canWrite]
    exact bytesWritable i hi
  have length' : entered.mem.canWrite (entered.readReg64 .x1 + 0#64) 8 = true := by
    rw [mem, output, write64_canWrite, write64_canWrite]
    exact lengthWritable
  have bytesApart : ∀ i, i ≤ 9 → ∀ j, j < 60 →
      entered.readReg64 .x3 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [cursor]
    have disjoint := apart (8 + i) (by omega) j hj
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using disjoint
  have lengthApart : ∀ i, i < 8 → ∀ j, j < 60 →
      entered.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [output]
    exact apart i (by omega) j hj
  obtain ⟨n, bound, rest, restFootprint, events⟩ := executeLoop_retires base 9 entered loaded' running' head' enough
    bytes' length' bytesApart lengthApart
    (by intro i hi; rw [cursor]; exact payloadData i (by omega))
    (by intro i hi; rw [output]; exact outputData i (by omega))
  refine ⟨firstTrace ++ n, by simp only [List.length_append]; omega, Retires.append first rest, firstFootprint.append restFootprint, ?_⟩
  rw [publicEvents, firstEvents, events, value, cursor, output]

theorem actual_observed_reference (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (bytesWritable : ∀ i, i ≤ 9 →
      s.mem.canWrite (s.readReg64 .x1 + 8 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (apart : ∀ i, i < 24 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    let value := UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.write64 (s.readReg64 .x1 + 8) 0).write64 (s.readReg64 .x1 + 8 + 8#64) 0
    let t := executeLoop base 9 (enter base s)
    ∃ steps, steps.length ≤ 65 ∧ Retires (program base) steps s t ∧
      t.mem = (cleared.writeBytes (s.readReg64 .x1 + 8) bytes).write64
        (s.readReg64 .x1) (BitVec.ofNat 64 bytes.length) ∧
      t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
      TraceFootprint base (fun a => InBuffer (s.readReg64 .x0) 8 a ∨ InBuffer (s.readReg64 .x1) 24 a) steps ∧
      steps = publicEvents base (s.readReg64 .x0) (s.readReg64 .x1) (s.mem.read64 (s.readReg64 .x0)) := by
  obtain ⟨steps, bound, run, footprint, publics⟩ := decoded_execution_retires base s loaded running entry
    readable writeFirst writeSecond bytesWritable lengthWritable apart
  obtain ⟨memory, status, ret, stack, running'⟩ := decoded_execution_reference base s readable writeFirst writeSecond
    bytesWritable lengthWritable
  exact ⟨steps, bound, run, memory, status, ret, stack, running', footprint, publics⟩

theorem actual_scheduled_reference (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (bytesWritable : ∀ i, i ≤ 9 →
      s.mem.canWrite (s.readReg64 .x1 + 8 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (apart : ∀ i, i < 24 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    let value := UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.write64 (s.readReg64 .x1 + 8) 0).write64 (s.readReg64 .x1 + 8 + 8#64) 0
    let t := executeLoop base 9 (enter base s)
    ∃ steps, steps.length ≤ 65 ∧ Retires (program base) steps s t ∧
      t.mem = (cleared.writeBytes (s.readReg64 .x1 + 8) bytes).write64
        (s.readReg64 .x1) (BitVec.ofNat 64 bytes.length) ∧
      (∀ slots : List (List (BitVec 64 × BitVec 8)),
        slots.length = steps.length + 1 →
        (∀ w ∈ slots.flatten, ∀ event ∈ steps, ∀ j : Fin 4,
          event.1 + BitVec.ofNat 64 j.val ≠ w.1) →
        (∀ w ∈ slots.flatten, ∀ event ∈ steps, ∀ p n, event.2 = some (p, n) →
          ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1) →
        Interleaves (program base) steps s (applyStateWrites t slots.flatten)) ∧
      t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status := by
  obtain ⟨steps, bound, run, memory, status, pc, stack, running', _, _⟩ :=
    actual_observed_reference base s loaded running entry readable writeFirst writeSecond
      bytesWritable lengthWritable apart
  refine ⟨steps, bound, run, memory, ?_, status, pc, stack, running'⟩
  intro slots size code data
  exact retires_schedule run slots size code data

private theorem writeReg64_read_other (s : State) (r q : Reg) (v : BitVec 64) (apart : r ≠ q) :
    (s.writeReg64 r v).readReg64 q = s.readReg64 q := by
  cases r <;> cases q <;> simp_all [State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  case gpr.gpr a b =>
    by_cases ha : a = 31#5 <;> by_cases hb : b = 31#5 <;> simp [ha, hb, Ne.symm apart]

private theorem setPC_readReg64 (s : State) (pc : BitVec 64) (q : Reg) :
    (s.setPC pc).readReg64 q = s.readReg64 q := by
  cases q <;> rfl

private theorem evalInst_preserves_reg (base : BitVec 64) (s : State) (inst : Instr)
    (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (q : Reg) (keep0 : Reg.x0 ≠ q) (keep2 : Reg.x2 ≠ q) (keep3 : Reg.x3 ≠ q) :
    ((program base).evalInst inst s).readReg64 q = s.readReg64 q := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have readable : s.mem.canRead (s.readReg64 .x0) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_load_input _ _ readable]
    exact writeReg64_read_other _ _ _ _ keep2
  · have grants : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true ∧ s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true := by
      simpa [accessGranted, evalAddrMode] using grant
    rw [eval_zero_output _ _ grants.1 grants.2]
    rfl
  · rw [eval_output_cursor]
    exact writeReg64_read_other _ _ _ _ keep3
  · rw [eval_compare_value]
    rfl
  · change ((if !s.pstate.c then s.setPC (s.pc + 20) else s.advancePC).readReg64 q) = _
    split <;> rfl
  · rw [eval_continuation_bit]
    exact writeReg64_read_other _ _ _ _ keep0
  · have writable : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_store_byte _ _ _ writable]
    exact writeReg64_read_other _ _ _ _ keep3
  · rw [eval_shift_value]
    exact writeReg64_read_other _ _ _ _ keep2
  · have jump : (program base).evalInst (.b (-20)) s = s.setPC (s.pc + 0xffffffffffffffec#64) := rfl
    exact (congrArg (fun t : State => t.readReg64 q) jump).trans (setPC_readReg64 s _ q)
  · have writable : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_store_byte _ _ _ writable]
    exact writeReg64_read_other _ _ _ _ keep3
  · rw [eval_sub_gpr]
    exact writeReg64_read_other _ _ _ _ keep3
  · rw [eval_sub_eight]
    exact writeReg64_read_other _ _ _ _ keep3
  · have writable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_store_length _ _ writable]
    rfl
  · have zero : (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s = (s.writeReg64 .x0 0).advancePC := rfl
    rw [zero]
    exact writeReg64_read_other _ _ _ _ keep0
  · have ret : (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := rfl
    exact (congrArg (fun t : State => t.readReg64 q) ret).trans (setPC_readReg64 s _ q)

theorem FirstReturnSchedule.preserves_reg {base stop : BitVec 64} {s t : State} {events : List Access}
    (run : FirstReturnSchedule (program base) stop events s t)
    (q : Reg) (keep0 : Reg.x0 ≠ q) (keep2 : Reg.x2 ≠ q) (keep3 : Reg.x3 ≠ q) :
    t.readReg64 q = s.readReg64 q := by
  induction run with
  | done _ _ => rfl
  | cpu _ step _ ih =>
    rw [ih]
    cases step with
    | exec _ _ leaf grant => exact evalInst_preserves_reg base _ _ leaf grant q keep0 keep2 keep3
  | peer _ _ _ _ _ _ ih => exact ih

/-- State outside the declared GPR, flags, PC and memory frame. -/
def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, pstate := PState.zero, mem := Memory.empty }

private theorem evalInst_preserves_ambient (base : BitVec 64) (s : State) (inst : Instr)
    (leaf : inst ∈ instructions) (grant : accessGranted s inst) :
    ambient ((program base).evalInst inst s) = ambient s := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have readable : s.mem.canRead (s.readReg64 .x0) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_load_input _ _ readable]
    rfl
  · have grants : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true ∧ s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true := by
      simpa [accessGranted, evalAddrMode] using grant
    rw [eval_zero_output _ _ grants.1 grants.2]
    rfl
  · rw [eval_output_cursor]
    rfl
  · rw [eval_compare_value]
    rfl
  · change ambient (if !s.pstate.c then s.setPC (s.pc + 20) else s.advancePC) = _
    split <;> rfl
  · rw [eval_continuation_bit]
    rfl
  · have writable : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_store_byte _ _ _ writable]
    rfl
  · rw [eval_shift_value]
    rfl
  · have jump : (program base).evalInst (.b (-20)) s = s.setPC (s.pc + 0xffffffffffffffec#64) := rfl
    have ambientPC (pc : BitVec 64) : ambient (s.setPC pc) = ambient s := rfl
    exact (congrArg ambient jump).trans (ambientPC _)
  · have writable : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_store_byte _ _ _ writable]
    rfl
  · rw [eval_sub_gpr]
    rfl
  · rw [eval_sub_eight]
    rfl
  · have writable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_store_length _ _ writable]
    rfl
  · rfl
  · rfl

theorem Retires.preserves_ambient {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) : ambient t = ambient s := by
  induction run with
  | done _ => rfl
  | next step _ ih =>
    rw [ih]
    cases step with
    | exec _ _ leaf grant => exact evalInst_preserves_ambient base _ _ leaf grant

theorem Retires.toRuns {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) : Runs (program base) events.length s t := by
  induction run with
  | done _ => exact .refl _
  | next step _ ih =>
    cases step with
    | exec running fetched _ _ =>
      exact .step (.exec running fetched) ih

set_option linter.unusedSimpArgs false in
private theorem step_deterministic (base : BitVec 64) {initial left right : State}
    (first : Step (program base) initial left) (second : Step (program base) initial right) :
    left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases first <;> cases second <;> simp_all [noHooks]

theorem Runs.deterministic {base : BitVec 64} {s t u : State} {n : Nat}
    (left : Runs (program base) n s t) (right : Runs (program base) n s u) : t = u := by
  induction left generalizing u with
  | refl _ => cases right; rfl
  | step head _ ih =>
    cases right with
    | step other rest =>
      have same := step_deterministic base head other
      subst same
      exact ih rest

theorem actual_first_return_output (base : BitVec 64) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (entry : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true)
    (bytesWritable : ∀ i, i ≤ 9 →
      s.mem.canWrite (s.readReg64 .x1 + 8 + BitVec.ofNat 64 i) 1 = true)
    (lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true)
    (apart : ∀ i, i < 24 → ∀ j, j < 60 →
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (returnOutside : ¬ InBuffer base 60 (s.readReg64 .lr)) :
    let value := UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.write64 (s.readReg64 .x1 + 8) 0).write64 (s.readReg64 .x1 + 8 + 8#64) 0
    let expected := (cleared.writeBytes (s.readReg64 .x1 + 8) bytes).write64
      (s.readReg64 .x1) (BitVec.ofNat 64 bytes.length)
    let t := executeLoop base 9 (enter base s)
    ∃ steps, steps.length ≤ 65 ∧ Retires (program base) steps s t ∧
      steps = publicEvents base (s.readReg64 .x0) (s.readReg64 .x1) (s.mem.read64 (s.readReg64 .x0)) ∧
      ∀ slots : List (List (BitVec 64 × BitVec 8)), slots.length = steps.length →
        (∀ w ∈ slots.flatten, ¬ InBuffer base 60 w.1 ∧
          ¬ InBuffer (s.readReg64 .x0) 8 w.1 ∧ ¬ InBuffer (s.readReg64 .x1) 24 w.1) →
        let scheduled := applyStateWrites t slots.flatten
        FirstReturnSchedule (program base) (s.readReg64 .lr) steps s scheduled ∧
        scheduled.readReg64 .x0 = 0 ∧ scheduled.pc = s.readReg64 .lr ∧
        scheduled.sp = s.sp ∧ scheduled.status = s.status ∧
        (∀ r, Reg.x0 ≠ r → Reg.x2 ≠ r → Reg.x3 ≠ r → scheduled.readReg64 r = s.readReg64 r) ∧
        ∀ i, i < 24 → scheduled.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i) =
          expected.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i) := by
  obtain ⟨steps, bound, run, memory, status, ret, stack, running', footprint, publics⟩ :=
    actual_observed_reference base s loaded running entry readable writeFirst writeSecond
      bytesWritable lengthWritable apart
  refine ⟨steps, bound, run, publics, ?_⟩
  intro slots size allowed
  have outside : ∀ event ∈ steps, event.1 ≠ s.readReg64 .lr := by
    intro event member hit
    obtain ⟨i, hi, offset⟩ := (footprint event member).1
    exact returnOutside ⟨i, by omega, hit.symm.trans offset⟩
  have code : ∀ w ∈ slots.flatten, ∀ event ∈ steps, ∀ j : Fin 4,
      event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
    intro w hw event member j hit
    obtain ⟨i, hi, offset⟩ := (footprint event member).1
    apply (allowed w hw).1
    refine ⟨i + j.val, by have := j.isLt; omega, ?_⟩
    simpa [offset, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm
  have data : ∀ w ∈ slots.flatten, ∀ event ∈ steps, ∀ p n,
      event.2 = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ w.1 := by
    intro w hw event member p n whereAt i hi hit
    rcases (footprint event member).2 p n whereAt i hi with atInput | atOutput
    · exact (allowed w hw).2.1 (hit ▸ atInput)
    · exact (allowed w hw).2.2 (hit ▸ atOutput)
  have scheduled := retires_schedule_first_return run _ ret outside slots size code data
  refine ⟨scheduled,
    by simpa [applyStateWrites_readReg64] using status, by simpa [applyStateWrites_pc] using ret,
    by simpa [applyStateWrites_sp] using stack, by simpa [applyStateWrites_status] using running', scheduled.preserves_reg, ?_⟩
  intro i hi
  rw [applyStateWrites_read8 _ _ _ (by
    intro w hw hit
    exact (allowed w hw).2.2 ⟨i, hi, hit.symm⟩)]
  rw [memory]

end Libp2p.VarintPut.ARM64
