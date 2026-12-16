import Models.GSSendExtARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.GSSendExt.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 32) 0 ∧ write (s.sp - 32) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => read (r64 s .x0) 1216 8
  | 7 => write (r64 s .x1) 16
  | 9 => write (r64 s .x1) 24
  | 11 => s.spAligned = true ∧ read s.sp 24 8
  | 12 => read (r64 s .x1) 8 8
  | 14 => s.spAligned = true ∧ read s.sp 16 8
  | 17 => s.mem.canWrite (r64 s .x2+0) 1 = true
  | 19 => s.mem.canWrite (r64 s .x2+1) 1 = true
  | 21 => s.mem.canWrite (r64 s .x2+2) 1 = true
  | 23 => s.mem.canWrite (r64 s .x2+3) 1 = true
  | 24 => read (r64 s .x1) 40 8
  | 25 => write (r64 s .x1) 8
  | 28 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 32
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x1
  | 4 => load .x2 (r64 s .x0) 1216
  | 5 => if (r64 s .x2 == 0) then s.setPC (base+108) else s.setPC next
  | 6 => write .x2 4
  | 7 => store (r64 s .x1) 16 .x2
  | 8 => write .x2 3
  | 9 => store (r64 s .x1) 24 .x2
  | 10 => (s.writeReg64 .lr next).setPC (base+7600)
  | 11 => load .x1 s.sp 24
  | 12 => load .x2 (r64 s .x1) 8
  | 13 => if (r64 s .x2 == 0) then s.setPC (base+108) else s.setPC next
  | 14 => load .x0 s.sp 16
  | 15 => write .x2 ((r64 s .x0) + (r64 s .x2))
  | 16 => write .x3 50
  | 17 => (s.setMem (s.mem.write8 (r64 s .x2+0) ((r64 s .x3).truncate 8))).setPC next
  | 18 => write .x3 2
  | 19 => (s.setMem (s.mem.write8 (r64 s .x2+1) ((r64 s .x3).truncate 8))).setPC next
  | 20 => write .x3 80
  | 21 => (s.setMem (s.mem.write8 (r64 s .x2+2) ((r64 s .x3).truncate 8))).setPC next
  | 22 => write .x3 1
  | 23 => (s.setMem (s.mem.write8 (r64 s .x2+3) ((r64 s .x3).truncate 8))).setPC next
  | 24 => load .x3 (r64 s .x1) 40
  | 25 => store (r64 s .x1) 8 .x3
  | 26 => (s.writeReg64 .lr next).setPC (base-44320)
  | 27 => write .x0 0
  | 28 =>
    let restored := (s.writeReg64 .sp (address s.sp 32)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 29 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 30 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals try bv_omega

end Libp2p.GSSendExt.ARM64
