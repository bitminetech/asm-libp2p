import Proofs.OnSentARM64Arithmetic
import Proofs.OnSentARM64Memory

namespace Libp2p.OnSent.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (compareFlags)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

@[simp] theorem site_next (base : Word) (i : Nat) : site base i + 4#64 = site base (i + 1) := by
  simp only [site, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]

theorem branch_miss (base : Word) : site base 7 + 44#64 = site base 18 := by
  simp only [site, BitVec.add_assoc]
  rfl

theorem branch_finish (base : Word) : site base 17 + 8#64 = site base 19 := by
  simp only [site, BitVec.add_assoc]
  rfl

theorem restore_sp (s : State) : frame s + 48#64 = s.sp := by
  simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  change s.sp + 0#64 = s.sp
  exact BitVec.add_zero _

theorem load_result (base : Word) (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 32#64) 8 = true) :
    (program base).evalInst instructions[6]! s =
      (s.writeReg64 .x8 (s.mem.read64 (s.sp + 32))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, aligned, readable, Memory.readSized, State.readReg64,
    State.writeReg]

theorem branch_result (base : Word) (s : State) :
    (program base).evalInst instructions[7]! s =
      (if s.readReg64 .x8 = 0 then s.setPC (s.pc + 44) else s.advancePC) := by
  change (program base).evalInst (.cbz .W64 false .x8 44) s = _
  simp [Program.evalInst, execInstWithSvc, State.readReg]

theorem load_buffers (base : Word) (s : State) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + 16#64) 8 = true)
    (r1 : s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[8]! s =
      ((s.writeReg64 .x0 (s.mem.read64 (s.sp + 16))).writeReg64 .x1
        (s.mem.read64 (s.sp + 16 + 8))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem load_inflight (base : Word) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x8 + 144#64) 8 = true) :
    (program base).evalInst instructions[10]! s =
      (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x8 + 144))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, readable, Memory.readSized,
    State.writeReg]

theorem load_count (base : Word) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x1 + 24#64) 8 = true) :
    (program base).evalInst instructions[11]! s =
      (s.writeReg64 .x10 (s.mem.read64 (s.readReg64 .x1 + 24))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, readable, Memory.readSized,
    State.writeReg]

theorem store_inflight (base : Word) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x8 + 144#64) 8 = true) :
    (program base).evalInst instructions[15]! s =
      (s.setMem (s.mem.write64 (s.readReg64 .x8 + 144) (s.readReg64 .x9))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, writable, Memory.writeSized, State.readReg]

theorem restore_pair (base : Word) (s : State) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[19]! s =
      (((s.writeReg64 .sp (s.sp + 48)).writeReg64 .x29 (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem set_success (base : Word) (s : State) :
    (program base).evalInst instructions[16]! s = (s.writeReg64 .x0 0).advancePC := rfl

theorem set_miss (base : Word) (s : State) :
    (program base).evalInst instructions[18]! s = (s.writeReg64 .x0 2).advancePC := rfl

theorem jump_finish (base : Word) (s : State) :
    (program base).evalInst instructions[17]! s = s.setPC (s.pc + 8) := rfl

theorem return_instruction (base : Word) (s : State) :
    (program base).evalInst instructions[20]! s = s.setPC (s.readReg64 .lr) := rfl

end Libp2p.OnSent.ARM64
