import Proofs.OnStreamCloseARM64Steps
import Models.MsTakeARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.MsTake.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => read (r64 s .x2) 8 8
  | 2 => read (r64 s .x2) 16 8
  | 3 => read (r64 s .x2) 0 8
  | 4 => read (r64 s .x0) 8 8
  | 11 => s.mem.canRead ((r64 s .x1) + (r64 s .x3)) 1 = true
  | 12 => s.mem.canWrite ((r64 s .x7) + (r64 s .x4)) 1 = true
  | 15 => write (r64 s .x0) 8
  | 21 => s.mem.canRead ((r64 s .x7) + (r64 s .x8)) 1 = true
  | 45 => write (r64 s .x0) 16
  | 47 => s.mem.canRead ((r64 s .x11) + (r64 s .x4)) 1 = true
  | 55 => write (r64 s .x2) 24
  | 56 => write (r64 s .x2) 32
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => load .x3 (r64 s .x2) 8
  | 1 => write .x1 ((r64 s .x1) + (r64 s .x3))
  | 2 => load .x5 (r64 s .x2) 16
  | 3 => load .x6 (r64 s .x2) 0
  | 4 => load .x4 (r64 s .x0) 8
  | 5 => write .x7 ((r64 s .x0) + 24)
  | 6 => write .x3 0
  | 7 => cmp (r64 s .x3) (r64 s .x5)
  | 8 => if s.pstate.c then s.setPC (base+208) else s.setPC next
  | 9 => cmp (r64 s .x4) (r64 s .x6)
  | 10 => if s.pstate.c then s.setPC (base+216) else s.setPC next
  | 11 => write .x11 ((s.mem.read8 ((r64 s .x1) + (r64 s .x3))).setWidth 64)
  | 12 => (s.setMem (s.mem.write8 ((r64 s .x7) + (r64 s .x4)) ((r64 s .x11).setWidth 8))).setPC next
  | 13 => write .x3 ((r64 s .x3) + 1)
  | 14 => write .x4 ((r64 s .x4) + 1)
  | 15 => store (r64 s .x0) 8 .x4
  | 16 => write .x8 0
  | 17 => write .x9 0
  | 18 => write .x10 0
  | 19 => cmp (r64 s .x8) (r64 s .x4)
  | 20 => if s.pstate.c then s.setPC (base+28) else s.setPC next
  | 21 => write .x11 ((s.mem.read8 ((r64 s .x7) + (r64 s .x8))).setWidth 64)
  | 22 => write .x8 ((r64 s .x8) + 1)
  | 23 => cmp (r64 s .x8) 10
  | 24 => if s.pstate.z then s.setPC (base+124) else s.setPC next
  | 25 => write .x12 ((r64 s .x11) &&& 127)
  | 26 => write .x12 ((r64 s .x12) <<< ((r64 s .x9).toNat % 64))
  | 27 => write .x10 ((r64 s .x10) + (r64 s .x12))
  | 28 => write .x9 ((r64 s .x9) + 7)
  | 29 => if (r64 s .x11)[7] then s.setPC (base+76) else s.setPC next
  | 30 => s.setPC (base+152)
  | 31 => if (r64 s .x11) = 0 then s.setPC (base+152) else s.setPC next
  | 32 => write .x11 ((r64 s .x11) &&& 254)
  | 33 => cmp (r64 s .x11) 128
  | 34 => if !s.pstate.z then s.setPC (base+216) else s.setPC next
  | 35 => cmp (r64 s .x4) 10
  | 36 => if s.pstate.z then s.setPC (base+28) else s.setPC next
  | 37 => s.setPC (base+216)
  | 38 => if (r64 s .x10) = 0 then s.setPC (base+216) else s.setPC next
  | 39 => write .x11 ((r64 s .x6) - (r64 s .x8))
  | 40 => cmp (r64 s .x11) (r64 s .x10)
  | 41 => if !s.pstate.c then s.setPC (base+216) else s.setPC next
  | 42 => write .x11 ((r64 s .x10) + (r64 s .x8))
  | 43 => cmp (r64 s .x4) (r64 s .x11)
  | 44 => if !s.pstate.c then s.setPC (base+28) else s.setPC next
  | 45 => store (r64 s .x0) 16 .x8
  | 46 => write .x11 ((r64 s .x0) + 23)
  | 47 => write .x11 ((s.mem.read8 ((r64 s .x11) + (r64 s .x4))).setWidth 64)
  | 48 => cmp (r64 s .x11) 10
  | 49 => if !s.pstate.z then s.setPC (base+216) else s.setPC next
  | 50 => write .x13 1
  | 51 => s.setPC (base+220)
  | 52 => write .x13 0
  | 53 => s.setPC (base+220)
  | 54 => write .x13 2
  | 55 => store (r64 s .x2) 24 .x3
  | 56 => store (r64 s .x2) 32 .x13
  | 57 => write .x0 0
  | 58 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 59 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3,execDataProc2, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals first | rfl | exact BitVec.add_comm _ _ | bv_omega

end Libp2p.MsTake.ARM64
