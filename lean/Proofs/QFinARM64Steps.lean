import Models.QFinARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.QFin.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + word i

abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  match i with
  | 0 => read (r64 s .x2) 16 8
  | 2 => read (r64 s .x0) 1320 8
  | 5 => read (r64 s .x0) 1488 8
  | 7 => s.mem.canRead (r64 s .x5 + (r64 s .x3 <<< 2)) 4 = true
  | 10 => read (r64 s .x0) 1312 8
  | 14 => read (r64 s .x0) 0 8
  | 17 => read (r64 s .x0) 16 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  match i with
  | 0 => load .x2 (r64 s .x2) 16
  | 1 => write .x3 (Slot.low32 (r64 s .x2))
  | 2 => load .x4 (r64 s .x0) 1320
  | 3 | 8 => flags (AddWithCarry64 (r64 s .x3) (~~~(r64 s .x4)) true).2
  | 4 | 9 => if s.pstate.c then s.setPC (base+80) else s.setPC next
  | 5 => load .x5 (r64 s .x0) 1488
  | 6 => write .x5 (r64 s .x0 + r64 s .x5)
  | 7 => write .x3 ((s.mem.read32 (r64 s .x5 + (r64 s .x3 <<< 2))).zeroExtend 64)
  | 10 => load .x4 (r64 s .x0) 1312
  | 11 => write .x5 368
  | 12 => write .x4 (r64 s .x4 + r64 s .x3 * r64 s .x5)
  | 13 => write .x0 (r64 s .x0 + r64 s .x4)
  | 14 => load .x4 (r64 s .x0) 0
  | 15 => write .x5 (Slot.high32 (r64 s .x4))
  | 16 => if r64 s .x5 = 0 then s.setPC (base+80) else s.setPC next
  | 17 => load .x5 (r64 s .x0) 16
  | 18 => flags (AddWithCarry64 (r64 s .x5) (~~~(r64 s .x2)) true).2
  | 19 => if s.pstate.z then s.setPC (base+88) else s.setPC next
  | 20 => write .x0 0
  | 21 => s.setPC (r64 s .lr)
  | 22 => write .x4 (r64 s .x4 <<< 32)
  | 23 => write .x2 (r64 s .x4 ||| r64 s .x3)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 24 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, Slot.low32, Slot.high32, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (128#64).msb = false by decide]
  all_goals try rfl
  all_goals try bv_omega

end Libp2p.QFin.ARM64
