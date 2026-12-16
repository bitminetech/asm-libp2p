import Models.StreamMsProtoARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.StreamMsProto.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 192) 0 ∧ write (s.sp - 192) 8
  | 1 | 9 | 10 | 16 | 17 => s.spAligned = true
  | 2 | 6 => read (r64 s .x1) 0 8
  | 3 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 4 => read (r64 s .x1) 8 8
  | 7 | 14 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 12 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 13 => s.spAligned = true ∧ read s.sp 48 8
  | 15 => s.spAligned = true ∧ write s.sp 48
  | 19 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 192
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => load .x3 (r64 s .x1) 0
  | 3 => (s.setMem (pair s.sp 16 .x0 .x3)).setPC next
  | 4 => load .x1 (r64 s .x1) 8
  | 5 => write .x1 (r64 s .x0 + r64 s .x1)
  | 6 => load .x3 (r64 s .x1) 0
  | 7 => (s.setMem (pair s.sp 32 .x3 .xzr)).setPC next
  | 8 => write .x1 (r64 s .x1+8)
  | 9 => write .x0 (s.sp+32)
  | 10 => write .x2 (s.sp+48)
  | 11 => (s.writeReg64 .lr next).setPC (base-9760)
  | 12 => ((s.writeReg64 .x0 (s.mem.read64 (s.sp+16))).writeReg64 .x3
      (s.mem.read64 (s.sp+24))).setPC next
  | 13 => load .x4 s.sp 48
  | 14 => (s.setMem (pair s.sp 32 .xzr .x4)).setPC next
  | 15 => store s.sp 48 .x3
  | 16 => write .x1 (s.sp+32)
  | 17 => write .x2 (s.sp+56)
  | 18 => (s.writeReg64 .lr next).setPC (base+67936)
  | 19 =>
    let restored := (s.writeReg64 .sp (address s.sp 192)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 20 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 21 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.StreamMsProto.ARM64
