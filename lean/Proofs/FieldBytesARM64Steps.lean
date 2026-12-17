import Proofs.OnStreamCloseARM64Steps
import Models.FieldBytesARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.FieldBytes.ARM64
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
  | 0 => read (r64 s .x1) 0 8
  | 2 => read (r64 s .x1) 8 8
  | 11 => s.mem.canRead ((r64 s .x0) + (r64 s .x3)) 1 = true
  | 51 => s.mem.canRead ((r64 s .x0) + (r64 s .x3)) 1 = true
  | 87 => read (r64 s .x1) 16 8
  | 90 => read (r64 s .x1) 8 8
  | 95 => write (r64 s .x1) 0
  | 96 => write (r64 s .x1) 8
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => load .x6 (r64 s .x1) 0
  | 1 => write .x0 ((r64 s .x0) + (r64 s .x6))
  | 2 => load .x8 (r64 s .x1) 8
  | 3 => write .x3 0
  | 4 => write .x9 0
  | 5 => cmp (r64 s .x8) 0
  | 6 => if s.pstate.z then s.setPC (base+300) else s.setPC next
  | 7 => write .x4 0
  | 8 => write .x5 0
  | 9 => cmp (r64 s .x3) (r64 s .x8)
  | 10 => if s.pstate.c then s.setPC (base+292) else s.setPC next
  | 11 => write .x6 ((s.mem.read8 ((r64 s .x0) + (r64 s .x3))).setWidth 64)
  | 12 => write .x3 ((r64 s .x3) + 1)
  | 13 => cmp (r64 s .x4) 63
  | 14 => if s.pstate.z then s.setPC (base+92) else s.setPC next
  | 15 => write .x7 ((r64 s .x6) + 0)
  | 16 => write .x7 ((r64 s .x7) &&& 127)
  | 17 => write .x7 ((r64 s .x7) <<< ((r64 s .x4).toNat % 64))
  | 18 => write .x5 ((r64 s .x5) + (r64 s .x7))
  | 19 => cmp (r64 s .x6) 128
  | 20 => if !s.pstate.c then s.setPC (base+100) else s.setPC next
  | 21 => write .x4 ((r64 s .x4) + 7)
  | 22 => s.setPC (base+36)
  | 23 => cmp (r64 s .x6) 0
  | 24 => if !s.pstate.z then s.setPC (base+292) else s.setPC next
  | 25 => cmp (r64 s .x9) 0
  | 26 => if !s.pstate.z then s.setPC (base+236) else s.setPC next
  | 27 => cmp (r64 s .x5) 8
  | 28 => if !s.pstate.c then s.setPC (base+292) else s.setPC next
  | 29 => write .x9 ((r64 s .x5) + 0)
  | 30 => write .x6 ((r64 s .x5) + 0)
  | 31 => write .x6 ((r64 s .x6) &&& 7)
  | 32 => cmp (r64 s .x6) 0
  | 33 => if s.pstate.z then s.setPC (base+28) else s.setPC next
  | 34 => cmp (r64 s .x6) 2
  | 35 => if s.pstate.z then s.setPC (base+28) else s.setPC next
  | 36 => cmp (r64 s .x6) 1
  | 37 => if s.pstate.z then s.setPC (base+180) else s.setPC next
  | 38 => cmp (r64 s .x6) 5
  | 39 => if !s.pstate.z then s.setPC (base+292) else s.setPC next
  | 40 => write .x8 ((r64 s .x8) - (r64 s .x3))
  | 41 => cmp (r64 s .x8) 4
  | 42 => if !s.pstate.c then s.setPC (base+292) else s.setPC next
  | 43 => write .x8 32
  | 44 => s.setPC (base+196)
  | 45 => write .x8 ((r64 s .x8) - (r64 s .x3))
  | 46 => cmp (r64 s .x8) 8
  | 47 => if !s.pstate.c then s.setPC (base+292) else s.setPC next
  | 48 => write .x8 64
  | 49 => write .x5 0
  | 50 => write .x4 0
  | 51 => write .x6 ((s.mem.read8 ((r64 s .x0) + (r64 s .x3))).setWidth 64)
  | 52 => write .x6 ((r64 s .x6) <<< ((r64 s .x4).toNat % 64))
  | 53 => write .x5 ((r64 s .x5) + (r64 s .x6))
  | 54 => write .x3 ((r64 s .x3) + 1)
  | 55 => write .x4 ((r64 s .x4) + 8)
  | 56 => cmp (r64 s .x4) (r64 s .x8)
  | 57 => if !s.pstate.z then s.setPC (base+204) else s.setPC next
  | 58 => s.setPC (base+276)
  | 59 => write .x6 ((r64 s .x9) + 0)
  | 60 => write .x6 ((r64 s .x6) &&& 7)
  | 61 => cmp (r64 s .x6) 0
  | 62 => if s.pstate.z then s.setPC (base+276) else s.setPC next
  | 63 => write .x8 ((r64 s .x8) - (r64 s .x3))
  | 64 => cmp (r64 s .x8) (r64 s .x5)
  | 65 => if !s.pstate.c then s.setPC (base+292) else s.setPC next
  | 66 => write .x4 ((r64 s .x3) + 0)
  | 67 => write .x3 ((r64 s .x3) + (r64 s .x5))
  | 68 => s.setPC (base+284)
  | 69 => write .x4 ((r64 s .x5) + 0)
  | 70 => write .x5 0
  | 71 => write .x8 1
  | 72 => s.setPC (base+320)
  | 73 => write .x8 (-1)
  | 74 => s.setPC (base+304)
  | 75 => write .x8 0
  | 76 => write .x9 0
  | 77 => write .x4 0
  | 78 => write .x5 0
  | 79 => write .x3 0
  | 80 => cmp (r64 s .x8) 1
  | 81 => if !s.pstate.z then s.setPC (base+372) else s.setPC next
  | 82 => write .x6 ((r64 s .x9) + 0)
  | 83 => write .x6 ((r64 s .x6) &&& 7)
  | 84 => cmp (r64 s .x6) 2
  | 85 => if !s.pstate.z then s.setPC (base+360) else s.setPC next
  | 86 => write .x9 ((r64 s .x9) >>> 3)
  | 87 => load .x7 (r64 s .x1) 16
  | 88 => cmp (r64 s .x9) (r64 s .x7)
  | 89 => if s.pstate.z then s.setPC (base+380) else s.setPC next
  | 90 => load .x8 (r64 s .x1) 8
  | 91 => write .x9 0
  | 92 => s.setPC (base+28)
  | 93 => write .x4 0
  | 94 => write .x5 0
  | 95 => store (r64 s .x1) 0 .x4
  | 96 => store (r64 s .x1) 8 .x5
  | 97 => write .x0 0
  | 98 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 99 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.FieldBytes.ARM64
