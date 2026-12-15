import Models.PBBytesARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.PBBytes.ARM64
open Arm64
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => read (r64 s .x0) 16 8
  | 2 => read (r64 s .x0) 24 8
  | 5 => read (r64 s .x0) 0 8
  | 17 | 27 => read (r64 s .x0) 8 8
  | 11 | 15 | 21 | 25 | 30 => s.mem.canWrite (r64 s .x4) 1 = true
  | 29 => read (r64 s .x1) 0 1
  | 36 => write (r64 s .x3) 0
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4 * (i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  match i with
  | 0 => load .x4 (r64 s .x0) 16
  | 1 => write .x1 (r64 s .x1 + r64 s .x4)
  | 2 => load .x4 (r64 s .x0) 24
  | 3 => write .x2 (r64 s .x2 + r64 s .x4)
  | 4 => write .x4 (r64 s .x2)
  | 5 => load .x5 (r64 s .x0) 0
  | 6 => write .x5 (r64 s .x5 <<< 3)
  | 7 => write .x5 (r64 s .x5 + 2)
  | 8 | 18 => flags (AddWithCarry64 (r64 s .x5) (~~~128) true).2
  | 9 | 19 => if !s.pstate.c then s.setPC (address base (4 * (i+6))) else s.setPC next
  | 10 | 20 => write .x6 (r64 s .x5 ||| 128)
  | 11 | 21 | 30 => (s.setMem (s.mem.write8 (r64 s .x4) ((r64 s .x6).truncate 8))).setPC next
  | 12 | 16 | 22 | 26 | 32 => write .x4 (r64 s .x4 + 1)
  | 13 | 23 => write .x5 (r64 s .x5 >>> 7)
  | 14 => s.setPC (base+32)
  | 24 => s.setPC (base+72)
  | 15 | 25 => (s.setMem (s.mem.write8 (r64 s .x4) ((r64 s .x5).truncate 8))).setPC next
  | 17 | 27 => load .x5 (r64 s .x0) 8
  | 28 => if r64 s .x5 == 0 then s.setPC (base+140) else s.setPC next
  | 29 => write .x6 ((s.mem.read8 (r64 s .x1)).zeroExtend 64)
  | 31 => write .x1 (r64 s .x1 + 1)
  | 33 => write .x5 (r64 s .x5 - 1)
  | 34 => s.setPC (base+112)
  | 35 => write .x4 (r64 s .x4 - r64 s .x2)
  | 36 => store (r64 s .x3) 0 .x4
  | 37 => write .x0 0
  | 38 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 39 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.PBBytes.ARM64
