import Requirements.MsIsARM64
import Proofs.ByteComparisonARM64Steps
import Proofs.QCloseARM64Setup

namespace Libp2p.MsIs.ARM64

open Arm64
open Discv5.Baseline (Address)
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
open Libp2p.Copy.ARM64 (subtract)

private abbrev x9 : Reg := .gpr 9
private abbrev x10 : Reg := .gpr 10
private abbrev x11 : Reg := .gpr 11
private abbrev x12 : Reg := .gpr 12

set_option linter.unusedSimpArgs false

theorem spill (base : Address) (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp - 64) 8 = true)
    (w1 : s.mem.canWrite (s.sp - 64 + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem ((s.mem.write64 (s.sp - 64) (s.readReg64 .x29)).write64
        (s.sp - 64 + 8) (s.readReg64 .lr))).writeReg64 .sp (s.sp - 64)).advancePC := by
  have disp : s.sp - 64#64 = s.sp + 0xffffffffffffffc0#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  have w0' : s.mem.canWrite (s.sp + 0xffffffffffffffc0#64) 8 = true := by
    simpa only [← disp] using w0
  have w1' : s.mem.canWrite (s.sp + 0xffffffffffffffc0#64 + 8#64) 8 = true := by
    simpa only [← disp] using w1
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0', w1', Memory.writeSized, disp]

theorem setFrame (base : Address) (s : State) :
    (program base).evalInst instructions[1]! s = (s.writeReg64 .x29 s.sp).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
    State.writeReg, evalAddSub, AddWithCarry64]
  rfl

theorem loadLength (base : Address) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    (program base).evalInst instructions[2]! s =
      (s.writeReg64 x9 (s.mem.read64 (s.readReg64 .x2))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.readSized, MemWidth.bytes, State.writeReg, grant]

theorem clearOutput (base : Address) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x3) 8 = true) :
    (program base).evalInst instructions[3]! s =
      (s.setMem (s.mem.write64 (s.readReg64 .x3) 0)).advancePC := by
  change s.mem.canWrite (s.regs.read 3#5) 8 = true at grant
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, grant, Memory.writeSized, State.readReg64]

theorem compareLength (base : Address) (s : State) :
    (program base).evalInst instructions[4]! s =
      (s.setPState (compareFlags (s.readReg64 x9) 128)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
    State.writeReg, evalAddSub, compareFlags]
  cases s <;> rfl

theorem flag_zero (a b : Address) : (compareFlags a b).z = (a == b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0) = _
  rw [subtract]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

theorem branchLength (base : Address) (s : State) (n : Address)
    (flags : s.pstate = compareFlags n 128) :
    (program base).evalInst instructions[5]! s =
      if maximumComparedBytes < n.toNat then s.setPC (s.pc + 48) else s.advancePC := by
  change (if s.pstate.c && !s.pstate.z then s.setPC (s.pc + 48) else s.advancePC) = _
  rw [flags, compare_carry, flag_zero]
  have bits : (n == 128#64) = decide (n.toNat = 128) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact BitVec.toNat_inj.symm
  change (if (decide ((128#64 : Address).toNat ≤ n.toNat) && !(n == 128#64)) then _ else _) = _
  rw [bits]
  unfold maximumComparedBytes
  by_cases gt : 128 < n.toNat
  · simp [gt, show 128 ≤ n.toNat by omega, show n.toNat ≠ 128 by omega]
  · by_cases eq : n.toNat = 128
    · simp [eq]
    · simp [gt, eq, show ¬ 128 ≤ n.toNat by omega]

theorem loadRecord (p : Program) (s : State) (dst : Reg) (off : Address)
    (grant : s.mem.canRead (s.readReg64 .x0 + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false dst (.Offset .x0 off)) s =
      (s.writeReg64 dst (s.mem.read64 (s.readReg64 .x0 + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.readSized, MemWidth.bytes, State.writeReg, grant]

theorem storePair (p : Program) (s : State) (r q : Reg) (off : Address)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + off) 8 = true)
    (w1 : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    p.evalInst (.stp .W64 r q (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 r)).write64
        (s.sp + off + 8) (s.readReg64 q))).advancePC := by
  change s.mem.canWrite (s.sp + off + 8#64) 8 = true at w1
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode, State.readReg64,
    checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem callCompare (base : Address) (s : State) (pc : s.pc = pcAt base 16) :
    (program base).evalInst instructions[16]! s =
      (s.writeReg64 .lr (resume base)).setPC (callee base) := by
  change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-25472#64)) = _
  rw [pc, call_target]
  unfold pcAt resume
  rw [BitVec.add_assoc]
  rfl

theorem restore (base : Address) (s : State) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[18]! s =
      (((s.writeReg64 .sp (s.sp + 64)).writeReg64 .x29 (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

end Libp2p.MsIs.ARM64
