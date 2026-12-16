import Models.ScoreDeliveryARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ScoreDelivery.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + word i

abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  match i with
  | 0 => read (r64 s .x1) 8 8
  | 1 => read (r64 s .x0) 920 8
  | 3 => read (r64 s .x0) 1344 8
  | 7 => read (r64 s .x3) 0 8
  | 9 => read (r64 s .x3) 8 8
  | 14 => read (r64 s .x1) 0 8
  | 15 => read (r64 s .x0) 1352 8
  | 17 => read (r64 s .x0) 1360 8
  | 21 => read (r64 s .x1) 16 8
  | 24 => read (r64 s .x0) 24 8
  | 26 => read (r64 s .x6) 368 8
  | 28 => s.mem.canWrite (r64 s .x0 + 24) 8 = true
  | 29 => read (r64 s .x0) 0 8
  | 31 => read (r64 s .x0) 32 8
  | 33 => read (r64 s .x6) 400 8
  | 35 => s.mem.canWrite (r64 s .x0 + 32) 8 = true
  | _ => True

def addOne (s : State) :=
  let v := fpAdd fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 2)
  (s.writeVReg64 0 v.1).orFpsr v.2

def applyCap (s : State) :=
  let v := fpMinMax fpFormat64 false false (s.readVReg64 0) (s.readVReg64 1)
  (s.writeVReg64 0 v.1).orFpsr v.2

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  match i with
  | 0 => load .x2 (r64 s .x1) 8
  | 1 => load .x3 (r64 s .x0) 920
  | 2 => if r64 s .x3 = 0 then s.setPC (base+44) else s.setPC next
  | 3 => load .x3 (r64 s .x0) 1344
  | 4 => write .x4 456
  | 5 => write .x3 (r64 s .x3 + r64 s .x2 * r64 s .x4)
  | 6 => write .x3 (r64 s .x0 + r64 s .x3)
  | 7 => load .x4 (r64 s .x3) 0
  | 8 => if r64 s .x4 = 0 then s.setPC (base+44) else s.setPC next
  | 9 => load .x4 (r64 s .x3) 8
  | 10 => if (r64 s .x4).getLsbD 1 then s.setPC (base+52) else s.setPC next
  | 11 => write .x0 0
  | 12 => s.setPC (r64 s .lr)
  | 13 => write .x6 (r64 s .x3)
  | 14 => load .x3 (r64 s .x1) 0
  | 15 => load .x4 (r64 s .x0) 1352
  | 16 => write .x2 (r64 s .x2 + r64 s .x3 * r64 s .x4)
  | 17 => load .x3 (r64 s .x0) 1360
  | 18 => write .x4 64
  | 19 => write .x3 (r64 s .x3 + r64 s .x2 * r64 s .x4)
  | 20 => write .x0 (r64 s .x0 + r64 s .x3)
  | 21 => load .x2 (r64 s .x1) 16
  | 22 => (s.writeVReg64 2 0x3ff0000000000000).setPC next
  | 23 => if r64 s .x2 = 0 then s.setPC (base+116) else s.setPC next
  | 24 => (s.writeVReg64 0 (s.mem.read64 (r64 s .x0 + 24))).setPC next
  | 25 | 32 => (addOne s).setPC next
  | 26 => (s.writeVReg64 1 (s.mem.read64 (r64 s .x6 + 368))).setPC next
  | 27 | 34 => (applyCap s).setPC next
  | 28 => (s.setMem (s.mem.write64 (r64 s .x0 + 24) (s.readVReg64 0))).setPC next
  | 29 => load .x3 (r64 s .x0) 0
  | 30 => if (r64 s .x3).getLsbD 1 then s.setPC next else s.setPC (base+44)
  | 31 => (s.writeVReg64 0 (s.mem.read64 (r64 s .x0 + 32))).setPC next
  | 33 => (s.writeVReg64 1 (s.mem.read64 (r64 s .x6 + 400))).setPC next
  | 35 => (s.setMem (s.mem.write64 (r64 s .x0 + 32) (s.readVReg64 0))).setPC next
  | 36 => write .x0 0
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
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, SimdMemSize.bytes, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try
    simp only [addOne,applyCap,State.writeVReg64,State.writeVReg128,State.orFpsr,pc,
      word,BitVec.add_assoc]
    try first | rfl | exact ⟨rfl,rfl⟩
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (128#64).msb = false by decide]
  all_goals try rfl
  all_goals try first | bv_omega | cases (s.regs.read 4#5)[1] <;> rfl | cases (s.regs.read 3#5)[1] <;> rfl

  all_goals exact ⟨rfl,rfl⟩

end Libp2p.ScoreDelivery.ARM64
