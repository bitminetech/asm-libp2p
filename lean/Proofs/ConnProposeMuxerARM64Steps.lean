import Models.ConnProposeMuxerARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ConnProposeMuxer.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => read (r64 s .x0) 152 8
  | 3 => read (r64 s .x0) 8 8
  | 5 => read (r64 s .x2) 0 8
  | 12 => write (r64 s .x0) 8
  | 14 => write (r64 s .x0) 152
  | 21 => s.mem.canRead (r64 s .x1 + r64 s .x2) 1 = true
  | 22 => s.mem.canWrite (r64 s .x5 + r64 s .x2) 1 = true
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  match i with
  | 0 => load .x5 (r64 s .x0) 152
  | 1 => flags (AddWithCarry64 (r64 s .x5) (~~~734) true).2
  | 2 => if s.pstate.c && !s.pstate.z then s.setPC (base+100) else s.setPC next
  | 3 => load .x6 (r64 s .x0) 8
  | 4 => write .x6 (r64 s .x6 ||| 16)
  | 5 => load .x7 (r64 s .x2) 0
  | 6 => flags (logic (r64 s .x7 &&& 1))
  | 7 => if !s.pstate.z then s.setPC (base+36) else s.setPC next
  | 8 => write .x6 (r64 s .x6 ||| 128)
  | 9 => flags (logic (r64 s .x6 &&& 128))
  | 10 => if s.pstate.z then s.setPC (base+48) else s.setPC next
  | 11 => write .x1 (r64 s .x1 + 40)
  | 12 => store (r64 s .x0) 8 .x6
  | 13 => write .x7 (r64 s .x5 + 34)
  | 14 => store (r64 s .x0) 152 .x7
  | 15 => write .x4 (r64 s .x0 + 160)
  | 16 => write .x5 (r64 s .x4 + r64 s .x5)
  | 17 => write .x3 34
  | 18 => write .x2 0
  | 19 => flags (AddWithCarry64 (r64 s .x2) (~~~(r64 s .x3)) true).2
  | 20 => if s.pstate.z then s.setPC (base+108) else s.setPC next
  | 21 => write .x6 ((s.mem.read8 (r64 s .x1 + r64 s .x2)).zeroExtend 64)
  | 22 => (s.setMem (s.mem.write8 (r64 s .x5 + r64 s .x2) ((r64 s .x6).truncate 8))).setPC next
  | 23 => write .x2 (r64 s .x2 + 1)
  | 24 => s.setPC (base+76)
  | 25 => write .x0 1
  | 26 => s.setPC (r64 s .lr)
  | 27 => write .x0 0
  | 28 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 29 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (128#64).msb = false by decide]
  all_goals try bv_omega

end Libp2p.ConnProposeMuxer.ARM64
