import Models.HeapFreeARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.HeapFree.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

abbrev r64 := State.readReg64
def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i

def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => read (r64 s .x1) 0 8
  | 2 => read (r64 s .x0) 1464 8
  | 7 => read (r64 s .x9) 0 8
  | 10 => read (r64 s .x0) 1976 8
  | 12 => write (r64 s .x0) 1976
  | 13 => read (r64 s .x0) 1472 8
  | 22 => read (r64 s .x9) 0 8
  | 25 => read (r64 s .x9) 8 8
  | 26 => read (r64 s .x9) 16 8
  | 27 => write (r64 s .x9) 0
  | 31 => write (r64 s .x9) 8
  | 33 => write (r64 s .x7) 0
  | 37 => write (r64 s .x9) 16
  | 45 => read (r64 s .x7) 0 8
  | 46 => write (r64 s .x9) 0
  | 47 => write (r64 s .x9) 8
  | 49 => write (r64 s .x9) 16
  | 53 => write (r64 s .x9) 16
  | 54 => write (r64 s .x7) 0
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  match i with
  | 0 => load .x3 (r64 s .x1) 0
  | 1 => if (r64 s .x3) = 0 then s.setPC (base+220) else s.setPC next
  | 2 => load .x2 (r64 s .x0) 1464
  | 3 => write .x3 ((r64 s .x3) - (r64 s .x2))
  | 4 => write .x3 ((r64 s .x3) - 16)
  | 5 => write .x2 ((r64 s .x0) + (r64 s .x2))
  | 6 => write .x9 ((r64 s .x2) + (r64 s .x3))
  | 7 => load .x6 (r64 s .x9) 0
  | 8 => write .x4 1
  | 9 => write .x4 (shift64 (r64 s .x4) .LSL (r64 s .x6).toNat)
  | 10 => load .x10 (r64 s .x0) 1976
  | 11 => write .x10 ((r64 s .x10) - (r64 s .x4))
  | 12 => store (r64 s .x0) 1976 .x10
  | 13 => load .x5 (r64 s .x0) 1472
  | 14 => write .x7 ((r64 s .x0) + 1592)
  | 15 => write .x7 ((r64 s .x7) + ((r64 s .x6) <<< (3 : Nat)))
  | 16 => write .x12 flag
  | 17 => write .x13 ((r64 s .x12) + (r64 s .x6))
  | 18 => flags (AddWithCarry64 (r64 s .x4) (~~~(r64 s .x5)) true).2
  | 19 => if s.pstate.z then s.setPC (base+176) else s.setPC next
  | 20 => write .x8 ((r64 s .x3) ^^^ (r64 s .x4))
  | 21 => write .x9 ((r64 s .x2) + (r64 s .x8))
  | 22 => load .x10 (r64 s .x9) 0
  | 23 => flags (AddWithCarry64 (r64 s .x10) (~~~(r64 s .x13)) true).2
  | 24 => if !s.pstate.z then s.setPC (base+176) else s.setPC next
  | 25 => load .x10 (r64 s .x9) 8
  | 26 => load .x11 (r64 s .x9) 16
  | 27 => store (r64 s .x9) 0 .x6
  | 28 => flags (AddWithCarry64 (r64 s .x11) 1 false).2
  | 29 => if s.pstate.z then s.setPC (base+132) else s.setPC next
  | 30 => write .x9 ((r64 s .x2) + (r64 s .x11))
  | 31 => store (r64 s .x9) 8 .x10
  | 32 => s.setPC (base+136)
  | 33 => store (r64 s .x7) 0 .x10
  | 34 => flags (AddWithCarry64 (r64 s .x10) 1 false).2
  | 35 => if s.pstate.z then s.setPC (base+152) else s.setPC next
  | 36 => write .x9 ((r64 s .x2) + (r64 s .x10))
  | 37 => store (r64 s .x9) 16 .x11
  | 38 => flags (AddWithCarry64 (r64 s .x8) (~~~(r64 s .x3)) true).2
  | 39 => write .x3 (if !s.pstate.c then (r64 s .x8) else (r64 s .x3))
  | 40 => write .x4 ((r64 s .x4) + (r64 s .x4))
  | 41 => write .x6 ((r64 s .x6) + 1)
  | 42 => write .x7 ((r64 s .x7) + 8)
  | 43 => s.setPC (base+68)
  | 44 => write .x9 ((r64 s .x2) + (r64 s .x3))
  | 45 => load .x10 (r64 s .x7) 0
  | 46 => store (r64 s .x9) 0 .x13
  | 47 => store (r64 s .x9) 8 .x10
  | 48 => write .x11 (-1)
  | 49 => store (r64 s .x9) 16 .x11
  | 50 => flags (AddWithCarry64 (r64 s .x10) 1 false).2
  | 51 => if s.pstate.z then s.setPC (base+216) else s.setPC next
  | 52 => write .x9 ((r64 s .x2) + (r64 s .x10))
  | 53 => store (r64 s .x9) 16 .x3
  | 54 => store (r64 s .x7) 0 .x3
  | 55 => write .x0 0
  | 56 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 57 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc2, flag, execCondSelect, ConditionHolds, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try bv_omega

end Libp2p.HeapFree.ARM64
