import Proofs.OnStreamCloseARM64Steps
import Models.OnTopicParamsARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.OnTopicParams.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 8 => read (r64 s .x3) 0 8
  | 16 => write (r64 s .x3) 0
  | 18 => write (r64 s .x3) 8
  | 21 => s.mem.canRead (r64 s .x1 + r64 s .x8) 8 = true
  | 22 => s.mem.canWrite (r64 s .x3 + r64 s .x8) 8 = true
  | 26 => write (r64 s .x2) 0
  | 29 => read (r64 s .x3) 8 8
  | 31 => write (r64 s .x3) 8
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next
  | 1 => if !s.pstate.z then s.setPC (base+116) else s.setPC next
  | 2 => write .x8 456
  | 3 => write .x8 (r64 s .x4 * r64 s .x8)
  | 4 => write .x3 (r64 s .x3 - r64 s .x8)
  | 5 => write .x7 0
  | 6 => cmp (r64 s .x7) (r64 s .x4)
  | 7 => if s.pstate.z then s.setPC (base+52) else s.setPC next
  | 8 => load .x8 (r64 s .x3) 0
  | 9 => if r64 s .x8 = 0 then s.setPC (base+60) else s.setPC next
  | 10 => write .x3 (r64 s .x3 + 456)
  | 11 => write .x7 (r64 s .x7 + 1)
  | 12 => s.setPC (base+24)
  | 13 => write .x7 sentinel
  | 14 => s.setPC (base+104)
  | 15 => write .x8 1
  | 16 => store (r64 s .x3) 0 .x8
  | 17 => write .x8 2
  | 18 => store (r64 s .x3) 8 .x8
  | 19 => write .x3 (r64 s .x3 + 16)
  | 20 => write .x8 0
  | 21 => write .x9 (s.mem.read64 (r64 s .x1 + r64 s .x8))
  | 22 => (s.setMem (s.mem.write64 (r64 s .x3 + r64 s .x8) (r64 s .x9))).setPC next
  | 23 => write .x8 (r64 s .x8 + 8)
  | 24 => cmp (r64 s .x8) 440
  | 25 => if !s.pstate.z then s.setPC (base+84) else s.setPC next
  | 26 => store (r64 s .x2) 0 .x7
  | 27 => write .x0 0
  | 28 => s.setPC (r64 s .lr)
  | 29 => load .x8 (r64 s .x3) 8
  | 30 => write .x8 (r64 s .x8 ||| 2)
  | 31 => store (r64 s .x3) 8 .x8
  | 32 => write .x3 (r64 s .x3 + 16)
  | 33 => write .x8 304
  | 34 => s.setPC (base+84)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 35 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [sentinel, TopicFind.sentinel, Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals try bv_omega

end Libp2p.OnTopicParams.ARM64
