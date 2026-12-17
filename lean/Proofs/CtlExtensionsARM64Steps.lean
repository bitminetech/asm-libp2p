import Proofs.OnStreamCloseARM64Steps
import Models.CtlExtensionsARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.CtlExtensions.ARM64
open Arm64
open PbNext (Word)
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => read (r64 s .x1) 16 8
  | 5 => read (r64 s .x1) 0 8
  | 7 => read (r64 s .x1) 8 8
  | 16 => s.mem.canRead ((r64 s .x0) + (r64 s .x3)) 1 = true
  | 56 => s.mem.canRead ((r64 s .x0) + (r64 s .x3)) 1 = true
  | 90 => read (r64 s .x1) 8 8
  | 93 => read (r64 s .x1) 16 8
  | 98 => write (r64 s .x1) 16
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => load .x2 (r64 s .x1) 16
  | 1 => write .x2 ((r64 s .x2) &&& 48)
  | 2 => cmp (r64 s .x2) 0
  | 3 => if !s.pstate.z then s.setPC (base+404) else s.setPC next
  | 4 => write .x2 0
  | 5 => load .x6 (r64 s .x1) 0
  | 6 => write .x0 ((r64 s .x0) + (r64 s .x6))
  | 7 => load .x8 (r64 s .x1) 8
  | 8 => write .x3 0
  | 9 => write .x9 0
  | 10 => cmp (r64 s .x8) 0
  | 11 => if s.pstate.z then s.setPC (base+320) else s.setPC next
  | 12 => write .x4 0
  | 13 => write .x5 0
  | 14 => cmp (r64 s .x3) (r64 s .x8)
  | 15 => if s.pstate.c then s.setPC (base+312) else s.setPC next
  | 16 => write .x6 ((s.mem.read8 ((r64 s .x0) + (r64 s .x3))).setWidth 64)
  | 17 => write .x3 ((r64 s .x3) + 1)
  | 18 => cmp (r64 s .x4) 63
  | 19 => if s.pstate.z then s.setPC (base+112) else s.setPC next
  | 20 => write .x7 ((r64 s .x6) + 0)
  | 21 => write .x7 ((r64 s .x7) &&& 127)
  | 22 => write .x7 ((r64 s .x7) <<< ((r64 s .x4).toNat % 64))
  | 23 => write .x5 ((r64 s .x5) + (r64 s .x7))
  | 24 => cmp (r64 s .x6) 128
  | 25 => if !s.pstate.c then s.setPC (base+120) else s.setPC next
  | 26 => write .x4 ((r64 s .x4) + 7)
  | 27 => s.setPC (base+56)
  | 28 => cmp (r64 s .x6) 0
  | 29 => if !s.pstate.z then s.setPC (base+312) else s.setPC next
  | 30 => cmp (r64 s .x9) 0
  | 31 => if !s.pstate.z then s.setPC (base+256) else s.setPC next
  | 32 => cmp (r64 s .x5) 8
  | 33 => if !s.pstate.c then s.setPC (base+312) else s.setPC next
  | 34 => write .x9 ((r64 s .x5) + 0)
  | 35 => write .x6 ((r64 s .x5) + 0)
  | 36 => write .x6 ((r64 s .x6) &&& 7)
  | 37 => cmp (r64 s .x6) 0
  | 38 => if s.pstate.z then s.setPC (base+48) else s.setPC next
  | 39 => cmp (r64 s .x6) 2
  | 40 => if s.pstate.z then s.setPC (base+48) else s.setPC next
  | 41 => cmp (r64 s .x6) 1
  | 42 => if s.pstate.z then s.setPC (base+200) else s.setPC next
  | 43 => cmp (r64 s .x6) 5
  | 44 => if !s.pstate.z then s.setPC (base+312) else s.setPC next
  | 45 => write .x8 ((r64 s .x8) - (r64 s .x3))
  | 46 => cmp (r64 s .x8) 4
  | 47 => if !s.pstate.c then s.setPC (base+312) else s.setPC next
  | 48 => write .x8 32
  | 49 => s.setPC (base+216)
  | 50 => write .x8 ((r64 s .x8) - (r64 s .x3))
  | 51 => cmp (r64 s .x8) 8
  | 52 => if !s.pstate.c then s.setPC (base+312) else s.setPC next
  | 53 => write .x8 64
  | 54 => write .x5 0
  | 55 => write .x4 0
  | 56 => write .x6 ((s.mem.read8 ((r64 s .x0) + (r64 s .x3))).setWidth 64)
  | 57 => write .x6 ((r64 s .x6) <<< ((r64 s .x4).toNat % 64))
  | 58 => write .x5 ((r64 s .x5) + (r64 s .x6))
  | 59 => write .x3 ((r64 s .x3) + 1)
  | 60 => write .x4 ((r64 s .x4) + 8)
  | 61 => cmp (r64 s .x4) (r64 s .x8)
  | 62 => if !s.pstate.z then s.setPC (base+224) else s.setPC next
  | 63 => s.setPC (base+296)
  | 64 => write .x6 ((r64 s .x9) + 0)
  | 65 => write .x6 ((r64 s .x6) &&& 7)
  | 66 => cmp (r64 s .x6) 0
  | 67 => if s.pstate.z then s.setPC (base+296) else s.setPC next
  | 68 => write .x8 ((r64 s .x8) - (r64 s .x3))
  | 69 => cmp (r64 s .x8) (r64 s .x5)
  | 70 => if !s.pstate.c then s.setPC (base+312) else s.setPC next
  | 71 => write .x4 ((r64 s .x3) + 0)
  | 72 => write .x3 ((r64 s .x3) + (r64 s .x5))
  | 73 => s.setPC (base+304)
  | 74 => write .x4 ((r64 s .x5) + 0)
  | 75 => write .x5 0
  | 76 => write .x8 1
  | 77 => s.setPC (base+340)
  | 78 => write .x8 (-1)
  | 79 => s.setPC (base+324)
  | 80 => write .x8 0
  | 81 => write .x9 0
  | 82 => write .x4 0
  | 83 => write .x5 0
  | 84 => write .x3 0
  | 85 => cmp (r64 s .x8) 1
  | 86 => if !s.pstate.z then s.setPC (base+372) else s.setPC next
  | 87 => cmp (r64 s .x9) 80
  | 88 => if !s.pstate.z then s.setPC (base+360) else s.setPC next
  | 89 => write .x2 ((r64 s .x4) + 0)
  | 90 => load .x8 (r64 s .x1) 8
  | 91 => write .x9 0
  | 92 => s.setPC (base+48)
  | 93 => load .x6 (r64 s .x1) 16
  | 94 => cmp (r64 s .x2) 0
  | 95 => if s.pstate.z then s.setPC (base+388) else s.setPC next
  | 96 => write .x6 ((r64 s .x6) ||| 64)
  | 97 => write .x6 ((r64 s .x6) ||| 32)
  | 98 => store (r64 s .x1) 16 .x6
  | 99 => write .x0 0
  | 100 => s.setPC (r64 s .lr)
  | 101 => write .x0 ((r64 s .x1) + 32)
  | 102 => write .x1 ((r64 s .x1) + 24)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 103 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3,execDataProc2, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals first | rfl | exact BitVec.add_comm _ _ | bv_omega

end Libp2p.CtlExtensions.ARM64
