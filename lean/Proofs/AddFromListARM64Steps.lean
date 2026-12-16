import Models.AddFromListARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.AddFromList.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

abbrev r64 := State.readReg64
def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i

def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp - 112) 0 ∧ write (s.sp - 112) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 40
  | 4 => read (r64 s .x1) 8 8
  | 6 => read (r64 s .x2) 0 4
  | 9 => s.spAligned = true ∧ write s.sp 24
  | 10 => s.spAligned = true ∧ write s.sp 32
  | 11 => s.spAligned = true ∧ write s.sp 48
  | 12 => read (r64 s .x1) 0 8
  | 13 => s.spAligned = true ∧ write s.sp 56
  | 14 => read (r64 s .x1) 16 8
  | 15 => s.spAligned = true ∧ write s.sp 64
  | 16 => s.spAligned = true ∧ read s.sp 16 8
  | 17 => s.spAligned = true
  | 19 => s.spAligned = true ∧ read s.sp 24 8
  | 20 => s.spAligned = true ∧ read s.sp 32 8
  | 21 => s.spAligned = true ∧ read s.sp 40 8
  | 24 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 112
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 40 .x1
  | 4 => load .x4 (r64 s .x1) 8
  | 5 => if (r64 s .x4 == 0) then s.setPC (base+92) else s.setPC next
  | 6 => write .x5 ((s.mem.read32 (r64 s .x2)).zeroExtend 64)
  | 7 => write .x2 (r64 s .x2+4)
  | 8 => write .x4 (r64 s .x4-1)
  | 9 => store s.sp 24 .x2
  | 10 => store s.sp 32 .x4
  | 11 => store s.sp 48 .x5
  | 12 => load .x3 (r64 s .x1) 0
  | 13 => store s.sp 56 .x3
  | 14 => load .x3 (r64 s .x1) 16
  | 15 => store s.sp 64 .x3
  | 16 => load .x0 s.sp 16
  | 17 => write .x1 (s.sp+48)
  | 18 => (s.writeReg64 .lr next).setPC (base-28128)
  | 19 => load .x2 s.sp 24
  | 20 => load .x4 s.sp 32
  | 21 => load .x1 s.sp 40
  | 22 => s.setPC (base+20)
  | 23 => write .x0 0
  | 24 =>
    let restored := (s.writeReg64 .sp (address s.sp 112)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 25 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 26 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals try simp [BitVec.add_comm, show (2#64).msb = false by decide]
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try rfl
  all_goals try bv_omega

end Libp2p.AddFromList.ARM64
