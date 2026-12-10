import Proofs.YamuxHeaderARM64Invocation
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.YamuxHeader.ARM64
open Arm64

/-- The peer-store operation and generic memory lemmas are shared with the
    varint-length schedule, rather than defining another concurrent machine. -/
abbrev patchState := Libp2p.VarintLength.ARM64.patchState

theorem reverse_flags_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.dataProc1 .W32 .REV16 .x10 .x10) (patchState s a b) =
      patchState ((program base).evalInst (.dataProc1 .W32 .REV16 .x10 .x10) s) a b := rfl

theorem reverse_id_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.dataProc1 .W32 .REV .x11 .x11) (patchState s a b) =
      patchState ((program base).evalInst (.dataProc1 .W32 .REV .x11 .x11) s) a b := rfl

theorem reverse_length_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.dataProc1 .W32 .REV .x12 .x12) (patchState s a b) =
      patchState ((program base).evalInst (.dataProc1 .W32 .REV .x12 .x12) s) a b := rfl

theorem status_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) (patchState s a b) =
      patchState ((program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s) a b := rfl

theorem return_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.ret .lr) (patchState s a b) =
      patchState ((program base).evalInst (.ret .lr) s) a b := rfl

theorem load_type_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (apart : ∀ i : Fin 8, s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x0 0)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x0 0)) s) a b := by
  have readablePatch : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x0) 8 = true := by
    change (s.mem.write8 a b).canRead (s.readReg64 .x0) 8 = true
    rw [Libp2p.VarintLength.ARM64.canRead_patch _ _ _ _ apart]
    exact readable
  rw [eval_load_type _ _ readablePatch, eval_load_type _ _ readable]
  have same := Libp2p.VarintLength.ARM64.read64_patch s.mem (s.readReg64 .x0) a b apart
  change ((s.setMem (s.mem.write8 a b)).writeReg64 .x9 ((s.mem.write8 a b).read64 (s.readReg64 .x0))).advancePC = _
  rw [same]
  rfl

theorem load_flags_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (readable : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (apart : ∀ i : Fin 8, s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst (.ldr .W64 .X64 false .x10 (.Offset .x1 0)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false .x10 (.Offset .x1 0)) s) a b := by
  have readablePatch : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x1) 8 = true := by
    change (s.mem.write8 a b).canRead (s.readReg64 .x1) 8 = true
    rw [Libp2p.VarintLength.ARM64.canRead_patch _ _ _ _ apart]
    exact readable
  rw [eval_load_flags _ _ readablePatch, eval_load_flags _ _ readable]
  have same := Libp2p.VarintLength.ARM64.read64_patch s.mem (s.readReg64 .x1) a b apart
  change ((s.setMem (s.mem.write8 a b)).writeReg64 .x10 ((s.mem.write8 a b).read64 (s.readReg64 .x1))).advancePC = _
  rw [same]
  rfl

theorem load_id_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (apart : ∀ i : Fin 8, s.readReg64 .x2 + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst (.ldr .W64 .X64 false .x11 (.Offset .x2 0)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false .x11 (.Offset .x2 0)) s) a b := by
  have readablePatch : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x2) 8 = true := by
    change (s.mem.write8 a b).canRead (s.readReg64 .x2) 8 = true
    rw [Libp2p.VarintLength.ARM64.canRead_patch _ _ _ _ apart]
    exact readable
  rw [eval_load_id _ _ readablePatch, eval_load_id _ _ readable]
  have same := Libp2p.VarintLength.ARM64.read64_patch s.mem (s.readReg64 .x2) a b apart
  change ((s.setMem (s.mem.write8 a b)).writeReg64 .x11 ((s.mem.write8 a b).read64 (s.readReg64 .x2))).advancePC = _
  rw [same]
  rfl

theorem load_length_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (readable : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (apart : ∀ i : Fin 8, s.readReg64 .x3 + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst (.ldr .W64 .X64 false .x12 (.Offset .x3 0)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false .x12 (.Offset .x3 0)) s) a b := by
  have readablePatch : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x3) 8 = true := by
    change (s.mem.write8 a b).canRead (s.readReg64 .x3) 8 = true
    rw [Libp2p.VarintLength.ARM64.canRead_patch _ _ _ _ apart]
    exact readable
  rw [eval_load_length _ _ readablePatch, eval_load_length _ _ readable]
  have same := Libp2p.VarintLength.ARM64.read64_patch s.mem (s.readReg64 .x3) a b apart
  change ((s.setMem (s.mem.write8 a b)).writeReg64 .x12 ((s.mem.write8 a b).read64 (s.readReg64 .x3))).advancePC = _
  rw [same]
  rfl

theorem write16_commute_patch (m : Memory) (p a : BitVec 64) (v : BitVec 16) (b : BitVec 8)
    (apart : ∀ i : Fin 2, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.write8 a b).write16 p v = (m.write16 p v).write8 a b := by
  have h0 := apart 0
  change a ≠ p + 0#64 at h0
  have h1 := apart 1
  change a ≠ p + 1#64 at h1
  simp only [Memory.write16, Libp2p.VarintLength.ARM64.write8_commute _ a (p + 0#64) b _ h0,
    Libp2p.VarintLength.ARM64.write8_commute _ a (p + 1#64) b _ h1]

theorem write32_commute_patch (m : Memory) (p a : BitVec 64) (v : BitVec 32) (b : BitVec 8)
    (apart : ∀ i : Fin 4, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.write8 a b).write32 p v = (m.write32 p v).write8 a b := by
  have h0 := apart 0
  change a ≠ p + 0#64 at h0
  have h1 := apart 1
  change a ≠ p + 1#64 at h1
  have h2 := apart 2
  change a ≠ p + 2#64 at h2
  have h3 := apart 3
  change a ≠ p + 3#64 at h3
  simp only [Memory.write32, Libp2p.VarintLength.ARM64.write8_commute _ a (p + 0#64) b _ h0,
    Libp2p.VarintLength.ARM64.write8_commute _ a (p + 1#64) b _ h1,
    Libp2p.VarintLength.ARM64.write8_commute _ a (p + 2#64) b _ h2,
    Libp2p.VarintLength.ARM64.write8_commute _ a (p + 3#64) b _ h3]

theorem store_zero_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (writable : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (apart : ∀ i : Fin 1, a ≠ (s.readReg64 .x4) + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.str .B8 .xzr (.Offset .x4 0)) (patchState s a b) =
      patchState ((program base).evalInst (.str .B8 .xzr (.Offset .x4 0)) s) a b := by
  have writablePatch : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x4 + 0) 1 = true := by
    change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 0) 1 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm] using writable
  rw [eval_store_zero _ _ (by simpa using writablePatch), eval_store_zero _ _ writable]
  have commutes := Libp2p.VarintLength.ARM64.write8_commute s.mem a (s.readReg64 .x4) b 0 (by simpa using apart 0)
  change (s.setMem ((s.mem.write8 a b).write8 (s.readReg64 .x4) 0)).advancePC = _
  rw [commutes]
  rfl

theorem store_type_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (writable : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (apart : ∀ i : Fin 1, a ≠ (s.readReg64 .x4 + 1) + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.str .B8 .x9 (.Offset .x4 1)) (patchState s a b) =
      patchState ((program base).evalInst (.str .B8 .x9 (.Offset .x4 1)) s) a b := by
  have writablePatch : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x4 + 1) 1 = true := by
    change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 1) 1 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm] using writable
  rw [eval_store_type _ _ (by simpa using writablePatch), eval_store_type _ _ writable]
  have commutes := Libp2p.VarintLength.ARM64.write8_commute s.mem a (s.readReg64 .x4 + 1) b ((s.readReg64 .x9).truncate 8) (by simpa using apart 0)
  change (s.setMem ((s.mem.write8 a b).write8 (s.readReg64 .x4 + 1) ((s.readReg64 .x9).truncate 8))).advancePC = _
  rw [commutes]
  rfl

theorem store_flags_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (writable : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (apart : ∀ i : Fin 2, a ≠ (s.readReg64 .x4 + 2) + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.str .H16 .x10 (.Offset .x4 2)) (patchState s a b) =
      patchState ((program base).evalInst (.str .H16 .x10 (.Offset .x4 2)) s) a b := by
  have writablePatch : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x4 + 2) 2 = true := by
    change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 2) 2 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm] using writable
  rw [eval_store_flags _ _ (by simpa using writablePatch), eval_store_flags _ _ writable]
  have commutes := write16_commute_patch s.mem (s.readReg64 .x4 + 2) a ((s.readReg64 .x10).truncate 16) b apart
  change (s.setMem ((s.mem.write8 a b).write16 (s.readReg64 .x4 + 2) ((s.readReg64 .x10).truncate 16))).advancePC = _
  rw [commutes]
  rfl

theorem store_id_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (writable : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (apart : ∀ i : Fin 4, a ≠ (s.readReg64 .x4 + 4) + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.str .W32 .x11 (.Offset .x4 4)) (patchState s a b) =
      patchState ((program base).evalInst (.str .W32 .x11 (.Offset .x4 4)) s) a b := by
  have writablePatch : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x4 + 4) 4 = true := by
    change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 4) 4 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm] using writable
  rw [eval_store_id _ _ (by simpa using writablePatch), eval_store_id _ _ writable]
  have commutes := write32_commute_patch s.mem (s.readReg64 .x4 + 4) a ((s.readReg64 .x11).truncate 32) b apart
  change (s.setMem ((s.mem.write8 a b).write32 (s.readReg64 .x4 + 4) ((s.readReg64 .x11).truncate 32))).advancePC = _
  rw [commutes]
  rfl

theorem store_length_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (writable : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true)
    (apart : ∀ i : Fin 4, a ≠ (s.readReg64 .x4 + 8) + BitVec.ofNat 64 i.val) :
    (program base).evalInst (.str .W32 .x12 (.Offset .x4 8)) (patchState s a b) =
      patchState ((program base).evalInst (.str .W32 .x12 (.Offset .x4 8)) s) a b := by
  have writablePatch : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x4 + 8) 4 = true := by
    change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 8) 4 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm] using writable
  rw [eval_store_length _ _ (by simpa using writablePatch), eval_store_length _ _ writable]
  have commutes := write32_commute_patch s.mem (s.readReg64 .x4 + 8) a ((s.readReg64 .x12).truncate 32) b apart
  change (s.setMem ((s.mem.write8 a b).write32 (s.readReg64 .x4 + 8) ((s.readReg64 .x12).truncate 32))).advancePC = _
  rw [commutes]
  rfl

/-- Observation records the actual width of each memory instruction. -/
abbrev Access := BitVec 64 × Option (BitVec 64 × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ _ _ _ mode => some ((evalAddrMode s mode).1, 8)
    | .str .B8 _ mode => some ((evalAddrMode s mode).1, 1)
    | .str .H16 _ mode => some ((evalAddrMode s mode).1, 2)
    | .str .W32 _ mode => some ((evalAddrMode s mode).1, 4)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ _ _ _ mode => s.mem.canRead (evalAddrMode s mode).1 8 = true
  | .str .B8 _ mode => s.mem.canWrite (evalAddrMode s mode).1 1 = true
  | .str .H16 _ mode => s.mem.canWrite (evalAddrMode s mode).1 2 = true
  | .str .W32 _ mode => s.mem.canWrite (evalAddrMode s mode).1 4 = true
  | _ => True

/-- Each modeled instruction commutes with a peer byte write outside its
    actual memory footprint. -/
theorem instruction_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ p n, (observe s inst).2 = some (p, n) → ∀ i : Fin n,
      p + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply load_type_patch base s a b
    · simpa [accessGranted, evalAddrMode] using grant
    · apply apart (s.readReg64 .x0) 8
      simp [observe, evalAddrMode]
  · apply load_flags_patch base s a b
    · simpa [accessGranted, evalAddrMode] using grant
    · apply apart (s.readReg64 .x1) 8
      simp [observe, evalAddrMode]
  · apply load_id_patch base s a b
    · simpa [accessGranted, evalAddrMode] using grant
    · apply apart (s.readReg64 .x2) 8
      simp [observe, evalAddrMode]
  · apply load_length_patch base s a b
    · simpa [accessGranted, evalAddrMode] using grant
    · apply apart (s.readReg64 .x3) 8
      simp [observe, evalAddrMode]
  · apply store_zero_patch base s a b
    · simpa [accessGranted, evalAddrMode] using grant
    · intro i equal
      have separate := apart (s.readReg64 .x4) 1 (by simp [observe, evalAddrMode]) i
      exact separate equal.symm
  · apply store_type_patch base s a b
    · simpa [accessGranted, evalAddrMode] using grant
    · intro i equal
      have separate := apart (s.readReg64 .x4 + 1) 1 (by simp [observe, evalAddrMode]) i
      exact separate equal.symm
  · exact reverse_flags_patch base s a b
  · apply store_flags_patch base s a b
    · simpa [accessGranted, evalAddrMode] using grant
    · intro i equal
      have separate := apart (s.readReg64 .x4 + 2) 2 (by simp [observe, evalAddrMode]) i
      exact separate equal.symm
  · exact reverse_id_patch base s a b
  · apply store_id_patch base s a b
    · simpa [accessGranted, evalAddrMode] using grant
    · intro i equal
      have separate := apart (s.readReg64 .x4 + 4) 4 (by simp [observe, evalAddrMode]) i
      exact separate equal.symm
  · exact reverse_length_patch base s a b
  · apply store_length_patch base s a b
    · simpa [accessGranted, evalAddrMode] using grant
    · intro i equal
      have separate := apart (s.readReg64 .x4 + 8) 4 (by simp [observe, evalAddrMode]) i
      exact separate equal.symm
  · exact status_patch base s a b
  · exact return_patch base s a b

theorem grant_patch (s : State) (a : BitVec 64) (b : BitVec 8) (inst : Instr)
    (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ p n, (observe s inst).2 = some (p, n) → ∀ i : Fin n,
      p + BitVec.ofNat 64 i.val ≠ a) :
    accessGranted (patchState s a b) inst := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have separate : ∀ i : Fin 8, s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ a := by
      apply apart (s.readReg64 .x0) 8
      simp [observe, evalAddrMode]
    have accessible : (s.mem.write8 a b).canRead (s.readReg64 .x0) 8 = true := by
      rw [Libp2p.VarintLength.ARM64.canRead_patch _ _ _ _ separate]
      simpa [accessGranted, evalAddrMode] using grant
    change (s.mem.write8 a b).canRead (s.readReg64 .x0 + 0) 8 = true
    simpa using accessible
  · have separate : ∀ i : Fin 8, s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ a := by
      apply apart (s.readReg64 .x1) 8
      simp [observe, evalAddrMode]
    have accessible : (s.mem.write8 a b).canRead (s.readReg64 .x1) 8 = true := by
      rw [Libp2p.VarintLength.ARM64.canRead_patch _ _ _ _ separate]
      simpa [accessGranted, evalAddrMode] using grant
    change (s.mem.write8 a b).canRead (s.readReg64 .x1 + 0) 8 = true
    simpa using accessible
  · have separate : ∀ i : Fin 8, s.readReg64 .x2 + BitVec.ofNat 64 i.val ≠ a := by
      apply apart (s.readReg64 .x2) 8
      simp [observe, evalAddrMode]
    have accessible : (s.mem.write8 a b).canRead (s.readReg64 .x2) 8 = true := by
      rw [Libp2p.VarintLength.ARM64.canRead_patch _ _ _ _ separate]
      simpa [accessGranted, evalAddrMode] using grant
    change (s.mem.write8 a b).canRead (s.readReg64 .x2 + 0) 8 = true
    simpa using accessible
  · have separate : ∀ i : Fin 8, s.readReg64 .x3 + BitVec.ofNat 64 i.val ≠ a := by
      apply apart (s.readReg64 .x3) 8
      simp [observe, evalAddrMode]
    have accessible : (s.mem.write8 a b).canRead (s.readReg64 .x3) 8 = true := by
      rw [Libp2p.VarintLength.ARM64.canRead_patch _ _ _ _ separate]
      simpa [accessGranted, evalAddrMode] using grant
    change (s.mem.write8 a b).canRead (s.readReg64 .x3 + 0) 8 = true
    simpa using accessible
  · change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 0) 1 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm,
      accessGranted, evalAddrMode] using grant
  · change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 1) 1 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm,
      accessGranted, evalAddrMode] using grant
  · trivial
  · change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 2) 2 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm,
      accessGranted, evalAddrMode] using grant
  · trivial
  · change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 4) 4 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm,
      accessGranted, evalAddrMode] using grant
  · trivial
  · change (s.mem.write8 a b).canWrite (s.readReg64 .x4 + 8) 4 = true
    simpa [Memory.canWrite, Libp2p.VarintLength.ARM64.write8_allPerm,
      accessGranted, evalAddrMode] using grant
  · trivial
  · trivial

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
  simp only [Program.fetchMem, Memory.canExec, Libp2p.VarintLength.ARM64.write8_allPerm,
    Memory.read32, Memory.read8, h0, h1, h2, h3]

/-- Observed CPU transitions retain the exact decoded footprint width. -/
inductive ObservedStep (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions)
      (grant : accessGranted s i) : ObservedStep p s (p.evalInst i s) (observe s i)

inductive ObservedRetires (p : Program) : List Access → State → State → Prop
  | done (s : State) : ObservedRetires p [] s s
  | next {event trace initial after final} : ObservedStep p initial after event →
      ObservedRetires p trace after final → ObservedRetires p (event :: trace) initial final

inductive Interleaves (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves p [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p trace after final → Interleaves p (event :: trace) initial final
  | peer {trace initial final} (a : BitVec 64) (b : BitVec 8)
      (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
      (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
      Interleaves p trace (patchState initial a b) final → Interleaves p trace initial final

theorem observed_patch {base : BitVec 64} {s t : State} {event : Access}
    (step : ObservedStep (program base) s t event) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    ObservedStep (program base) (patchState s a b) (patchState t a b) event := by
  cases step with
  | exec running fetched leaf grant =>
    have fetchedPatch : (program base).fetchMem (patchState s a b).mem (patchState s a b).pc = some _ :=
      (fetch_patch base s a b code).trans fetched
    have allowed := grant_patch s a b _ leaf grant data
    have commute := instruction_patch base s a b _ leaf grant data
    rw [← commute]
    change ObservedStep (program base) (patchState s a b)
      ((program base).evalInst _ (patchState s a b)) (observe (patchState s a b) _)
    exact .exec running fetchedPatch leaf allowed

end Libp2p.YamuxHeader.ARM64
