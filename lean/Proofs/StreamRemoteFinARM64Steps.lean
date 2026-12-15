import Proofs.OnStreamCloseARM64Steps
import Models.StreamRemoteFinARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.StreamRemoteFin.ARM64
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
  | 0 => read (r64 s .x0) 24 8
  | 5 => read (r64 s .x0) 32 8
  | 13 => read (r64 s .x1) 0 8
  | 14 => read (r64 s .x1) 8 8
  | 15 => read (r64 s .x1) 16 8
  | 22 => read (r64 s .x2) 0 8
  | 25 => write (r64 s .x1) 16
  | 26 => write (r64 s .x6) 0
  | 27 => write (r64 s .x6) 8
  | 28 => write (r64 s .x6) 16
  | 29 => write (r64 s .x0) 24
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => load .x3 (r64 s .x0) 24
  | 1 => if (r64 s .x3).getLsbD 6 then s.setPC (base+120) else s.setPC next
  | 2 => write .x3 (r64 s .x3 ||| 64)
  | 3 => if (r64 s .x3).getLsbD 4 then s.setPC next else s.setPC (base+20)
  | 4 => write .x3 (r64 s .x3 ||| 256)
  | 5 => load .x4 (r64 s .x0) 32
  | 6 => cmp (r64 s .x4) 3
  | 7 => if s.pstate.z then s.setPC (base+48) else s.setPC next
  | 8 => cmp (r64 s .x4) 1
  | 9 => if s.pstate.c && !s.pstate.z then s.setPC (base+116) else s.setPC next
  | 10 => write .x3 (r64 s .x3 ||| 8)
  | 11 => s.setPC (base+116)
  | 12 => if (r64 s .x3).getLsbD 7 then s.setPC next else s.setPC (base+116)
  | 13 => load .x5 (r64 s .x1) 0
  | 14 => load .x6 (r64 s .x1) 8
  | 15 => load .x7 (r64 s .x1) 16
  | 16 => write .x6 (r64 s .x6 + r64 s .x7)
  | 17 => write .x5 (r64 s .x5 - r64 s .x6)
  | 18 => cmp (r64 s .x5) 24
  | 19 => if !s.pstate.c then s.setPC (base+128) else s.setPC next
  | 20 => write .x6 (r64 s .x1 + r64 s .x6)
  | 21 => write .x7 (r64 s .x7 + 24)
  | 22 => load .x8 (r64 s .x2) 0
  | 23 => write .x9 24
  | 24 => write .x10 14
  | 25 => store (r64 s .x1) 16 .x7
  | 26 => store (r64 s .x6) 0 .x9
  | 27 => store (r64 s .x6) 8 .x10
  | 28 => store (r64 s .x6) 16 .x8
  | 29 => store (r64 s .x0) 24 .x3
  | 30 => write .x0 0
  | 31 | 33 => s.setPC (r64 s .lr)
  | 32 => write .x0 1
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 34 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals first | rfl | exact BitVec.add_comm _ _ | bv_omega | cases (s.regs.read 3#5)[7] <;> rfl | cases (s.regs.read 3#5)[4] <;> rfl | cases (s.regs.read 3#5)[6] <;> rfl

end Libp2p.StreamRemoteFin.ARM64
