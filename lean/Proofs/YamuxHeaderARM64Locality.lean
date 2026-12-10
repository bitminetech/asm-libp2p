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

end Libp2p.YamuxHeader.ARM64
