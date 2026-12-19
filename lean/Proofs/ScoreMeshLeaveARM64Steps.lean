import Models.ScoreMeshLeaveARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ScoreMeshLeave.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + word i

abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  match i with
  | 0 => read (r64 s .x3) 0 8
  | 2 => read (r64 s .x1) 0 8
  | 4 => read (r64 s .x1) 8 8
  | 6 => read (r64 s .x0) 0 8
  | 8 => read (r64 s .x2) 0 8
  | 9 => read (r64 s .x0) 8 8
  | 11 => read (r64 s .x1) 408 8
  | 14 => read (r64 s .x0) 32 8
  | 15 => read (r64 s .x1) 392 8
  | 20 => read (r64 s .x0) 40 8
  | 22 => s.mem.canWrite (r64 s .x0 + 40) 8 = true
  | _ => True

def mathStep (s : State) (v : Word × BitVec 32) :=
  (s.writeVReg64 0 v.1).orFpsr v.2

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  match i with
  | 0 => load .x4 (r64 s .x3) 0
  | 1 | 3 => if r64 s .x4 = 0 then s.setPC (base+92) else s.setPC next
  | 2 => load .x4 (r64 s .x1) 0
  | 4 => load .x4 (r64 s .x1) 8
  | 5 | 7 => if (r64 s .x4).getLsbD 1 then s.setPC next else s.setPC (base+92)
  | 6 => load .x4 (r64 s .x0) 0
  | 8 => load .x4 (r64 s .x2) 0
  | 9 => load .x5 (r64 s .x0) 8
  | 10 => write .x4 (r64 s .x4 - r64 s .x5)
  | 11 => load .x5 (r64 s .x1) 408
  | 12 => (s.setPState (AddWithCarry64 (r64 s .x4) (~~~(r64 s .x5)) true).2).setPC next
  | 13 => if ConditionHolds .LS s.pstate then s.setPC (base+92) else s.setPC next
  | 14 => (s.writeVReg64 0 (s.mem.read64 (r64 s .x0 + 32))).setPC next
  | 15 => (s.writeVReg64 1 (s.mem.read64 (r64 s .x1 + 392))).setPC next
  | 16 =>
    let v := fpCmp fpFormat64 false (s.readVReg64 0) (s.readVReg64 1)
    ((s.setPState v.1).orFpsr v.2).setPC next
  | 17 => if s.pstate.n then s.setPC next else s.setPC (base+92)
  | 18 => (mathStep s (fpSub fpFormat64 .RNE (s.readVReg64 1) (s.readVReg64 0))).setPC next
  | 19 => (mathStep s (fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 0))).setPC next
  | 20 => (s.writeVReg64 1 (s.mem.read64 (r64 s .x0 + 40))).setPC next
  | 21 => (mathStep s (fpAdd fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1))).setPC next
  | 22 => (s.setMem (s.mem.write64 (r64 s .x0 + 40) (s.readVReg64 0))).setPC next
  | 23 => write .x0 0
  | 24 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 25 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, SimdMemSize.bytes, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try
    simp only [mathStep,State.writeVReg64,State.writeVReg128,State.orFpsr,pc,
      word,BitVec.add_assoc]
    try first | rfl | exact ⟨rfl,rfl⟩
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (128#64).msb = false by decide]
  all_goals try rfl
  all_goals try first | bv_omega | cases (s.regs.read 4#5)[1] <;> rfl | cases (s.regs.read 3#5)[1] <;> rfl

  all_goals try exact ⟨rfl,rfl⟩
  all_goals cases s.pstate.n <;> rfl

end Libp2p.ScoreMeshLeave.ARM64
