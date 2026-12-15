import Models.GSAllocARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.GSAlloc.ARM64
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
  | 1 => read (r64 s .x1) 8 8
  | 5 => read (r64 s .x0) 1472 8
  | 16 => read (r64 s .x5) 0 8
  | 25 => read (r64 s .x0) 1464 8
  | 28 => write (r64 s .x2) 0
  | 30 => read (r64 s .x8) 8 8
  | 31 => write (r64 s .x5) 0
  | 37 => write (r64 s .x9) 16
  | 38 => read (r64 s .x2) 8 8
  | 40 => write (r64 s .x8) 16
  | 41 => write (r64 s .x8) 24
  | 42 => write (r64 s .x8) 32
  | 49 => write (r64 s .x5) 0
  | 53 => write (r64 s .x9) 0
  | 55 => write (r64 s .x9) 8
  | 56 => write (r64 s .x9) 16
  | 58 => write (r64 s .x8) 0
  | 59 => read (r64 s .x0) 1976 8
  | 61 => write (r64 s .x0) 1976
  | 64 => write (r64 s .x2) 0
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4 * (i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  match i with
  | 0 => write .x2 (r64 s .x1)
  | 1 => load .x1 (r64 s .x1) 8
  | 2 => write .x3 (6)
  | 3 => write .x4 (64)
  | 4 => write .x5 ((r64 s .x0) + 1640)
  | 5 => load .x6 (r64 s .x0) 1472
  | 6 => flags (AddWithCarry64 (r64 s .x4) (~~~(r64 s .x6)) true).2
  | 7 => if s.pstate.c && !s.pstate.z then s.setPC (base+256) else s.setPC next
  | 8 => write .x7 ((r64 s .x4) - 40)
  | 9 => flags (AddWithCarry64 (r64 s .x7) (~~~(r64 s .x1)) true).2
  | 10 => if s.pstate.c then s.setPC (base+60) else s.setPC next
  | 11 => write .x3 ((r64 s .x3) + 1)
  | 12 => write .x4 ((r64 s .x4) + (r64 s .x4))
  | 13 => write .x5 ((r64 s .x5) + 8)
  | 14 => s.setPC (base+24)
  | 15 => write .x1 (r64 s .x4)
  | 16 => load .x7 (r64 s .x5) 0
  | 17 => flags (AddWithCarry64 (r64 s .x7) 1 false).2
  | 18 => if !s.pstate.z then s.setPC (base+100) else s.setPC next
  | 19 => flags (AddWithCarry64 (r64 s .x4) (~~~(r64 s .x6)) true).2
  | 20 => if s.pstate.z then s.setPC (base+256) else s.setPC next
  | 21 => write .x3 ((r64 s .x3) + 1)
  | 22 => write .x4 ((r64 s .x4) + (r64 s .x4))
  | 23 => write .x5 ((r64 s .x5) + 8)
  | 24 => s.setPC (base+64)
  | 25 => load .x8 (r64 s .x0) 1464
  | 26 => write .x8 ((r64 s .x8) + (r64 s .x7))
  | 27 => write .x9 ((r64 s .x8) + 16)
  | 28 => store (r64 s .x2) 0 .x9
  | 29 => write .x8 ((r64 s .x0) + (r64 s .x8))
  | 30 => load .x9 (r64 s .x8) 8
  | 31 => store (r64 s .x5) 0 .x9
  | 32 => flags (AddWithCarry64 (r64 s .x9) 1 false).2
  | 33 => if s.pstate.z then s.setPC (base+152) else s.setPC next
  | 34 => write .x9 ((r64 s .x9) - (r64 s .x7))
  | 35 => write .x9 ((r64 s .x8) + (r64 s .x9))
  | 36 => write .x10 (-1)
  | 37 => store (r64 s .x9) 16 .x10
  | 38 => load .x9 (r64 s .x2) 8
  | 39 => write .x10 (-1)
  | 40 => store (r64 s .x8) 16 .x10
  | 41 => store (r64 s .x8) 24 .x9
  | 42 => store (r64 s .x8) 32 .xzr
  | 43 => flags (AddWithCarry64 (r64 s .x4) (~~~(r64 s .x1)) true).2
  | 44 => if s.pstate.z then s.setPC (base+232) else s.setPC next
  | 45 => write .x3 ((r64 s .x3) - 1)
  | 46 => write .x4 (r64 s .x4 >>> 1)
  | 47 => write .x5 ((r64 s .x5) - 8)
  | 48 => write .x9 ((r64 s .x7) + (r64 s .x4))
  | 49 => store (r64 s .x5) 0 .x9
  | 50 => write .x9 ((r64 s .x8) + (r64 s .x4))
  | 51 => write .x10 (4294967296)
  | 52 => write .x10 ((r64 s .x10) + (r64 s .x3))
  | 53 => store (r64 s .x9) 0 .x10
  | 54 => write .x10 (-1)
  | 55 => store (r64 s .x9) 8 .x10
  | 56 => store (r64 s .x9) 16 .x10
  | 57 => s.setPC (base+172)
  | 58 => store (r64 s .x8) 0 .x3
  | 59 => load .x9 (r64 s .x0) 1976
  | 60 => write .x9 ((r64 s .x9) + (r64 s .x4))
  | 61 => store (r64 s .x0) 1976 .x9
  | 62 => write .x0 (0)
  | 63 => s.setPC (r64 s .lr)
  | 64 => store (r64 s .x2) 0 .xzr
  | 65 => write .x0 (0)
  | 66 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 67 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.GSAlloc.ARM64
