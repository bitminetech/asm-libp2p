import Proofs.OnStreamCloseARM64Steps
import Models.PeerTopicARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.PeerTopic.ARM64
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
  | 0 => read (r64 s .x1) 16 8
  | 3 => read (r64 s .x0) 8 8
  | 4 => read (r64 s .x0) 16 8
  | 6 => read (r64 s .x0) 0 8
  | 11 => read (r64 s .x2) 0 8
  | 12 => read (r64 s .x2) 8 8
  | 14 => write (r64 s .x0) 16
  | 15 => write (r64 s .x5) 0
  | 17 => write (r64 s .x5) 8
  | 18 => write (r64 s .x5) 16
  | 19 => write (r64 s .x5) 24
  | 21 => s.mem.canWrite (r64 s .x5 + r64 s .x4) 8 = true
  | 22 => write (r64 s .x5) 32
  | 28 => s.mem.canRead (r64 s .x1 + r64 s .x2) 1 = true
  | 29 => s.mem.canWrite (r64 s .x5 + r64 s .x2) 1 = true
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => load .x3 (r64 s .x1) 16
  | 1 => write .x4 (r64 s .x3 + 47)
  | 2 => write .x4 (r64 s .x4 &&& 0xfffffffffffffff8)
  | 3 => load .x5 (r64 s .x0) 8
  | 4 => load .x6 (r64 s .x0) 16
  | 5 => write .x5 (r64 s .x5 + r64 s .x6)
  | 6 => load .x7 (r64 s .x0) 0
  | 7 => write .x7 (r64 s .x7 - r64 s .x5)
  | 8 => cmp (r64 s .x7) (r64 s .x4)
  | 9 => if !s.pstate.c then s.setPC (base+136) else s.setPC next
  | 10 => write .x5 (r64 s .x0 + r64 s .x5)
  | 11 => load .x7 (r64 s .x2) 0
  | 12 => load .x8 (r64 s .x2) 8
  | 13 => write .x6 (r64 s .x6 + r64 s .x4)
  | 14 => store (r64 s .x0) 16 .x6
  | 15 => store (r64 s .x5) 0 .x4
  | 16 => write .x6 19
  | 17 => store (r64 s .x5) 8 .x6
  | 18 => store (r64 s .x5) 16 .x7
  | 19 => store (r64 s .x5) 24 .x8
  | 20 => write .x4 (r64 s .x4 - 8)
  | 21 => (s.setMem (s.mem.write64 (r64 s .x5 + r64 s .x4) 0)).setPC next
  | 22 => store (r64 s .x5) 32 .x3
  | 23 => write .x1 (r64 s .x1 + 32)
  | 24 => write .x5 (r64 s .x5 + 40)
  | 25 => write .x2 0
  | 26 => cmp (r64 s .x2) (r64 s .x3)
  | 27 => if s.pstate.z then s.setPC (base+128) else s.setPC next
  | 28 => write .x6 ((s.mem.read8 (r64 s .x1 + r64 s .x2)).setWidth 64)
  | 29 => (s.setMem (s.mem.write8 (r64 s .x5 + r64 s .x2) ((r64 s .x6).truncate 8))).setPC next
  | 30 => write .x2 (r64 s .x2 + 1)
  | 31 => s.setPC (base+104)
  | 32 => write .x0 0
  | 33 | 35 => s.setPC (r64 s .lr)
  | 34 => write .x0 1
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 36 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals try bv_omega

end Libp2p.PeerTopic.ARM64
