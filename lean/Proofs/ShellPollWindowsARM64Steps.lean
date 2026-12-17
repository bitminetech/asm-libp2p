import Models.ShellPollWindowsARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellPollWindows.ARM64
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
  | 2 => read (r64 s (.gpr 2)) 0 8
  | 3 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 4 => read (r64 s .x1) 0 8
  | 7 => s.spAligned = true ∧ read s.sp 16 8
  | 11 => s.spAligned = true ∧ read s.sp 24 8
  | 12 => write (r64 s (.gpr 9)) 0
  | 14 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 32
  match i with
  | 0 => ((s.setMem (pair f 0 .x29 .lr)).writeReg64 .sp f).setPC next
  | 1 => write .x29 s.sp
  | 2 => write (.gpr 2) (s.mem.read64 (r64 s (.gpr 2)))
  | 3 => (s.setMem (pair s.sp 16 (.gpr 2) (.gpr 3))).setPC next
  | 4 => write .x1 (s.mem.read64 (r64 s .x1))
  | 5 => (s.writeReg64 .lr next).setPC (base+219872)
  | 6 => if (r64 s .x0).getLsbD 31 = false then s.setPC (base+40) else s.setPC next
  | 7 => write .x0 (s.mem.read64 (s.sp+16))
  | 8 => (s.writeReg64 .lr next).setPC (base+220412)
  | 9 => write .x0 0
  | 10 => write .x0 (((r64 s .x0).setWidth 32).setWidth 64)
  | 11 => write (.gpr 9) (s.mem.read64 (s.sp+24))
  | 12 => store (r64 s (.gpr 9)) 0 .x0
  | 13 => write .x0 0
  | 14 =>
    let restored := (s.writeReg64 .sp (address s.sp 32)).writeReg64 .x29 (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 15 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 16 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg, BitVec.add_assoc] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      BitVec.add_assoc, evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (2#64).msb = false by decide]
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try simp [grant,BitVec.add_assoc]
  all_goals
    have z (v : BitVec 32) : v.setWidth 64 = 0#64 ↔ v = 0#32 := by
      constructor
      · intro h; simpa using congrArg (BitVec.setWidth 32) h
      · intro h; rw [h]; rfl
    try simp [z]

end Libp2p.ShellPollWindows.ARM64
