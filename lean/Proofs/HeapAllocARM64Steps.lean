import Models.HeapAllocARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.HeapAlloc.ARM64
open Arm64
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

abbrev address (p : Word) (n : Nat) := p + word n
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => read (r64 s .x1) 0 8
  | 4 => read (r64 s .x0) 1472 8
  | 15 => read (r64 s .x5) 0 8
  | 24 => read (r64 s .x0) 1464 8
  | 27 => write (r64 s .x2) 0
  | 29 => read (r64 s .x8) 8 8
  | 30 => write (r64 s .x5) 0
  | 36 => write (r64 s .x9) 16
  | 43 => write (r64 s .x5) 0
  | 47 => write (r64 s .x9) 0
  | 49 => write (r64 s .x9) 8
  | 50 => write (r64 s .x9) 16
  | 52 => write (r64 s .x8) 0
  | 53 => read (r64 s .x0) 1976 8
  | 55 => write (r64 s .x0) 1976
  | 58 => write (r64 s .x2) 0
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4 * (i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  match i with
  | 0 => load .x1 (r64 s .x1) 0
  | 1 => write .x3 (6)
  | 2 => write .x4 (64)
  | 3 => write .x5 ((r64 s .x0) + 1640)
  | 4 => load .x6 (r64 s .x0) 1472
  | 5 => flags (AddWithCarry64 (r64 s .x4) (~~~(r64 s .x6)) true).2
  | 6 => if s.pstate.c && !s.pstate.z then s.setPC (base+232) else s.setPC next
  | 7 => write .x7 ((r64 s .x4) - 16)
  | 8 => flags (AddWithCarry64 (r64 s .x7) (~~~(r64 s .x1)) true).2
  | 9 => if s.pstate.c then s.setPC (base+56) else s.setPC next
  | 10 => write .x3 ((r64 s .x3) + 1)
  | 11 => write .x4 ((r64 s .x4) + (r64 s .x4))
  | 12 => write .x5 ((r64 s .x5) + 8)
  | 13 => s.setPC (base+20)
  | 14 => write .x1 (r64 s .x4)
  | 15 => load .x7 (r64 s .x5) 0
  | 16 => flags (AddWithCarry64 (r64 s .x7) 1 false).2
  | 17 => if !s.pstate.z then s.setPC (base+96) else s.setPC next
  | 18 => flags (AddWithCarry64 (r64 s .x4) (~~~(r64 s .x6)) true).2
  | 19 => if s.pstate.z then s.setPC (base+232) else s.setPC next
  | 20 => write .x3 ((r64 s .x3) + 1)
  | 21 => write .x4 ((r64 s .x4) + (r64 s .x4))
  | 22 => write .x5 ((r64 s .x5) + 8)
  | 23 => s.setPC (base+60)
  | 24 => load .x8 (r64 s .x0) 1464
  | 25 => write .x8 ((r64 s .x8) + (r64 s .x7))
  | 26 => write .x9 ((r64 s .x8) + 16)
  | 27 => store (r64 s .x2) 0 .x9
  | 28 => write .x8 ((r64 s .x0) + (r64 s .x8))
  | 29 => load .x9 (r64 s .x8) 8
  | 30 => store (r64 s .x5) 0 .x9
  | 31 => flags (AddWithCarry64 (r64 s .x9) 1 false).2
  | 32 => if s.pstate.z then s.setPC (base+148) else s.setPC next
  | 33 => write .x9 ((r64 s .x9) - (r64 s .x7))
  | 34 => write .x9 ((r64 s .x8) + (r64 s .x9))
  | 35 => write .x10 (-1)
  | 36 => store (r64 s .x9) 16 .x10
  | 37 => flags (AddWithCarry64 (r64 s .x4) (~~~(r64 s .x1)) true).2
  | 38 => if s.pstate.z then s.setPC (base+208) else s.setPC next
  | 39 => write .x3 ((r64 s .x3) - 1)
  | 40 => write .x4 (r64 s .x4 >>> 1)
  | 41 => write .x5 ((r64 s .x5) - 8)
  | 42 => write .x9 ((r64 s .x7) + (r64 s .x4))
  | 43 => store (r64 s .x5) 0 .x9
  | 44 => write .x9 ((r64 s .x8) + (r64 s .x4))
  | 45 => write .x10 (4294967296)
  | 46 => write .x10 ((r64 s .x10) + (r64 s .x3))
  | 47 => store (r64 s .x9) 0 .x10
  | 48 => write .x10 (-1)
  | 49 => store (r64 s .x9) 8 .x10
  | 50 => store (r64 s .x9) 16 .x10
  | 51 => s.setPC (base+148)
  | 52 => store (r64 s .x8) 0 .x3
  | 53 => load .x9 (r64 s .x0) 1976
  | 54 => write .x9 ((r64 s .x9) + (r64 s .x4))
  | 55 => store (r64 s .x0) 1976 .x9
  | 56 => write .x0 (0)
  | 57 => s.setPC (r64 s .lr)
  | 58 => store (r64 s .x2) 0 .xzr
  | 59 => write .x0 (0)
  | 60 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 61 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (128#64).msb = false by decide]
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try bv_omega

end Libp2p.HeapAlloc.ARM64
