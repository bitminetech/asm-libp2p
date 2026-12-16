import Models.StreamQueueARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.StreamQueue.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

abbrev r64 := State.readReg64
def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i

def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp - 48) 0 ∧ write (s.sp - 48) 8
  | 1 => s.spAligned = true
  | 2 | 13 => read (r64 s .x1) 8 8
  | 4 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 5 => s.spAligned = true ∧ write s.sp 32
  | 7 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 8 => s.spAligned = true ∧ read s.sp 32 8
  | 9 => read (r64 s .x1) 0 8
  | 11 => read (r64 s .x1) 16 8
  | 14 => read (r64 s .x4) 96 8
  | 15 => read (r64 s .x4) 104 8
  | 18 => write (r64 s .x4) 88
  | 21 => write (r64 s .x6) 0
  | 22 => write (r64 s .x4) 96
  | 24 => write (r64 s .x4) 104
  | 27 => read (r64 s .x2) 0 1
  | 28 => s.mem.canWrite (r64 s .x3) 1 = true
  | 36 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 48
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => load .x3 (r64 s .x1) 8
  | 3 => if r64 s .x3 = 0 then s.setPC (base+132) else s.setPC next
  | 4 => (s.setMem (pair s.sp 16 .x0 .x1)).setPC next
  | 5 => store s.sp 32 .x2
  | 6 => (s.writeReg64 .lr next).setPC (base-272)
  | 7 => ((s.writeReg64 .x0 (s.mem.read64 (s.sp+16))).writeReg64 .x1
      (s.mem.read64 (s.sp+24))).setPC next
  | 8 => load .x2 s.sp 32
  | 9 => load .x3 (r64 s .x1) 0
  | 10 => if r64 s .x3 = 0 then s.setPC (base+140) else s.setPC next
  | 11 => load .x4 (r64 s .x1) 16
  | 12 => write .x4 (r64 s .x0 + r64 s .x4)
  | 13 => load .x5 (r64 s .x1) 8
  | 14 => load .x6 (r64 s .x4) 96
  | 15 => load .x7 (r64 s .x4) 104
  | 16 => (s.setPState (AddWithCarry64 (r64 s .x6) 1 false).2).setPC next
  | 17 => if !s.pstate.z then s.setPC (base+80) else s.setPC next
  | 18 => store (r64 s .x4) 88 .x3
  | 19 => s.setPC (base+88)
  | 20 => write .x6 (r64 s .x0 + r64 s .x6)
  | 21 => store (r64 s .x6) 0 .x3
  | 22 => store (r64 s .x4) 96 .x3
  | 23 => write .x7 (r64 s .x7 + r64 s .x5)
  | 24 => store (r64 s .x4) 104 .x7
  | 25 => write .x3 (r64 s .x0 + r64 s .x3)
  | 26 => write .x3 (r64 s .x3+24)
  | 27 => write .x4 ((s.mem.read8 (r64 s .x2)).zeroExtend 64)
  | 28 => (s.setMem (s.mem.write8 (r64 s .x3) ((r64 s .x4).truncate 8))).setPC next
  | 29 => write .x2 (r64 s .x2+1)
  | 30 => write .x3 (r64 s .x3+1)
  | 31 => write .x5 (r64 s .x5-1)
  | 32 => if r64 s .x5 = 0 then s.setPC next else s.setPC (base+108)
  | 33 => write .x0 0
  | 34 => s.setPC (base+144)
  | 35 => write .x0 1
  | 36 =>
    let restored := (s.writeReg64 .sp (address s.sp 48)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 37 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 38 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp_all only [Bool.true_eq_false, false_implies]
  all_goals try split <;> rfl
  all_goals try bv_omega

end Libp2p.StreamQueue.ARM64
