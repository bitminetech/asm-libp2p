import Requirements.TopicTidyARM64
import Proofs.ShellSizeARM64Steps
import Proofs.ShellAddressARM64Steps

namespace Libp2p.TopicTidy.ARM64
open Arm64

theorem load_field (base : BitVec 64) (s : State) (rd : Reg) (offset : BitVec 64)
    (grant : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false rd (.Offset .x0 offset)) s =
      (s.writeReg64 rd (field s offset)).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x0 + offset) 8 then _ else _) = _
  simp [grant, field, Memory.readSized, State.writeReg]

theorem combine_fields (base : BitVec 64) (s : State) :
    (program base).evalInst (.logicalShift .W64 .ORR .x1 .x1 .x2 .LSL 0) s =
      (s.writeReg64 .x1 (s.readReg64 .x1 ||| s.readReg64 .x2)).advancePC := by
  change (s.writeReg64 .x1 (s.readReg64 .x1 ||| (s.readReg64 .x2 <<< 0))).advancePC = _
  simp

theorem conditional_release (base : BitVec 64) (s : State)
    (acc : s.readReg64 .x1 = field s 8 ||| field s 312 ||| field s 288 ||| field s 296) :
    (program base).evalInst instructions[7]! s =
      if release s then s.advancePC else s.setPC (s.pc + 8) := by
  change (program base).evalInst (.cbz .W64 true .x1 8) s = _
  rw [ShellAddress.ARM64.branchNonzero, acc]
  have h := gate (field s 8) (field s 312) (field s 288) (field s 296)
  change (_ = 0#64 ↔ release s) at h
  by_cases zero : release s
  · rw [if_pos zero, h.mpr zero]
    rfl
  · have nonzero := mt h.mp zero
    rw [if_neg zero, if_pos (bne_iff_ne.mpr (show _ ≠ (0 : BitVec 64) from nonzero))]

theorem clear_used (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x0) 8 = true) :
    (program base).evalInst instructions[8]! s =
      (s.setMem (s.mem.write64 (s.readReg64 .x0) 0)).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x0 + 0) 8 then _ else _) = _
  simp [grant, Memory.writeSized, BitVec.add_zero]
  rfl

theorem return_status (base : BitVec 64) (s : State) :
    (program base).evalInst instructions[9]! s = (s.writeReg64 .x0 0).advancePC := rfl

theorem return_to_caller (base : BitVec 64) (s : State) :
    (program base).evalInst instructions[10]! s = s.setPC (s.readReg64 .lr) := rfl

end Libp2p.TopicTidy.ARM64
