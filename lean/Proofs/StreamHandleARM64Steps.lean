import Requirements.StreamHandleARM64
import Proofs.MplexHeaderARM64
import Proofs.HandleARM64Steps

namespace Libp2p.StreamHandle.ARM64

open Arm64
open Handle.ARM64 (x2 x3 load store write)
open MplexHeader.ARM64 (sp_alignment)

variable [placement : Placement]

abbrev stack := frame

set_option linter.unusedSimpArgs false in
theorem spill_return (base : Val) (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (stack s) 8 = true)
    (w1 : s.mem.canWrite (stack s + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem ((s.mem.write64 (stack s) (s.readReg64 .x29)).write64
        (stack s + 8) (s.readReg64 .lr))).writeReg64 .sp (stack s)).advancePC := by
  simp only [stack, frame] at w0 w1 ⊢
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

set_option linter.unusedSimpArgs false in
theorem set_frame (base : Val) (s : State) :
    (program base).evalInst instructions[1]! s = write s .x29 s.sp := by
  simp [instructions, write, Program.evalInst, execInstWithSvc, execAddSubImm,
    State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
  rfl

set_option linter.unusedSimpArgs false in
theorem read_input (base : Val) (s : State)
    (r : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    (program base).evalInst instructions[2]! s = load s x3 (s.readReg64 .x1) := by
  simp [instructions, load, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, r, Memory.readSized, State.writeReg]

set_option linter.unusedSimpArgs false in
theorem read_table (base : Val) (s : State)
    (r : s.mem.canRead (s.readReg64 .x0 + 1312#64) 8 = true) :
    (program base).evalInst instructions[4]! s = load s x3 (s.readReg64 .x0 + 1312) := by
  simp [instructions, load, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, r, Memory.readSized, State.writeReg]

set_option linter.unusedSimpArgs false in
theorem stack_store (base : Val) (s : State) (offset : Val)
    (aligned : s.spAligned = true) (w : s.mem.canWrite (s.sp + offset) 8 = true) :
    (program base).evalInst (.str .X64 x3 (.Offset .sp offset)) s =
      store s (s.sp + offset) (s.readReg64 x3) := by
  simp [store, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.readReg64, aligned, w, Memory.writeSized]

theorem scale_lo (base : Val) (s : State) :
    (program base).evalInst instructions[6]! s = write s x3 0x6f4e := rfl

theorem scale_mid (base : Val) (s : State) :
    (program base).evalInst instructions[7]! s =
      write s x3 ((s.readReg64 x3 &&& 0xffffffff0000ffff) ||| 0xd37a0000) := rfl

theorem scale_hi (base : Val) (s : State) :
    (program base).evalInst instructions[8]! s =
      write s x3 ((s.readReg64 x3 &&& 0xffff0000ffffffff) ||| 0x100000000) := rfl

set_option linter.unusedSimpArgs false in
theorem descriptor (base : Val) (s : State) :
    (program base).evalInst instructions[10]! s = write s .x1 (s.sp + 16) := by
  simp [instructions, write, Program.evalInst, execInstWithSvc, execAddSubImm,
    State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.add_comm, State.readReg64]

theorem branch_leaf (base : Val) (s : State) (pc : s.pc = site base 11) :
    (program base).evalInst instructions[11]! s =
      (s.writeReg64 .lr (site base 12)).setPC (leaf base) := by
  change (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + callDelta) = _
  rw [pc, call_target, site, site, BitVec.add_assoc]
  rfl

set_option linter.unusedSimpArgs false in
theorem restore_return (base : Val) (s : State) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[12]! s =
      (((s.writeReg64 .sp (s.sp + 48)).writeReg64 .x29 (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem ret (base : Val) (s : State) :
    (program base).evalInst instructions[13]! s = s.setPC (s.readReg64 .lr) := rfl

omit placement in
theorem stack_aligned (s : State) (aligned : s.sp.toNat % 16 = 0) : (stack s).toNat % 16 = 0 := by
  change (s.sp + 18446744073709551568#64).toNat % 16 = 0
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (show 16 ∣ 2^64 by decide)]
  change (s.sp.toNat + 18446744073709551568) % 16 = 0
  omega

end Libp2p.StreamHandle.ARM64
