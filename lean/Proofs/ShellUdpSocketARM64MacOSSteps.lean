import Models.ShellUdpSocketARM64MacOS
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellUdpSocket.ARM64.MacOS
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
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => read (r64 s .x0) 0 8
  | 8 => s.spAligned = true ∧ read s.sp 16 8
  | 9 => write (r64 s (.gpr 9)) 0
  | 15 => s.spAligned = true ∧ read s.sp 16 8
  | 16 => read (r64 s (.gpr 9)) 40 8
  | 19 => read (r64 s .x0) 0 4
  | 20 => s.spAligned = true ∧ read s.sp 16 8
  | 21 => read (r64 s (.gpr 9)) 0 8
  | 23 => write (r64 s (.gpr 9)) 0
  | 28 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 2 => store s.sp 16 .x0
  | 3 => write .x0 (s.mem.read64 (r64 s .x0))
  | 4 => write .x1 2
  | 5 => write (.gpr 2) 0
  | 6 => (s.writeReg64 .lr next).setPC (base+120)
  | 7 => write .x0 (((r64 s .x0).setWidth 32).signExtend 64)
  | 8 => write (.gpr 9) (s.mem.read64 (s.sp+16))
  | 9 => store (r64 s (.gpr 9)) 0 .x0
  | 10 => write (.gpr 10) ((r64 s .x0)+1)
  | 11 => s.setPC (if (r64 s (.gpr 10)) = 0 then base+72 else next)
  | 12 => write .x0 (r64 s (.gpr 9))
  | 13 => write .x1 ((r64 s (.gpr 9))+40)
  | 14 => (s.writeReg64 .lr next).setPC (base-464)
  | 15 => write (.gpr 9) (s.mem.read64 (s.sp+16))
  | 16 => write (.gpr 10) (s.mem.read64 ((r64 s (.gpr 9))+40))
  | 17 => s.setPC (if (r64 s (.gpr 10)) = 0 then base+108 else next)
  | 18 => (s.writeReg64 .lr next).setPC (base+124)
  | 19 => write (.gpr 10) ((s.mem.read32 (r64 s .x0)).setWidth 64)
  | 20 => write (.gpr 9) (s.mem.read64 (s.sp+16))
  | 21 => write .x0 (s.mem.read64 (r64 s (.gpr 9)))
  | 22 => write (.gpr 10) (-(r64 s (.gpr 10)))
  | 23 => store (r64 s (.gpr 9)) 0 (.gpr 10)
  | 24 => write (.gpr 10) ((r64 s .x0)+1)
  | 25 => s.setPC (if (r64 s (.gpr 10)) = 0 then base+108 else next)
  | 26 => (s.writeReg64 .lr next).setPC (base+128)
  | 27 => write .x0 0
  | 28 =>
    let restored := (s.writeReg64 .sp (address s.sp 32)).writeReg64 .x29 (s.mem.read64 s.sp)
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
  all_goals try rw [BitVec.add_comm 1#64,BitVec.add_assoc]
  all_goals try rfl
  all_goals try rw [BitVec.neg_eq_not_add,BitVec.add_comm 1#64]
  change s.regs.read 0#5 &&& 4294967295#64 ||| (if (s.regs.read 0#5)[31] then
    BitVec.allOnes 64 else 0) &&& ~~~4294967295#64 = _
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have mask : (4294967295#64)[i] = decide (i < 32) := by
    exact (show ∀ j : Fin 64, (4294967295#64)[j.val]'j.isLt = decide (j.val < 32) by decide +kernel) ⟨i,hi⟩
  rw [BitVec.getElem_or,BitVec.getElem_and,BitVec.getElem_and,BitVec.getElem_not,
    BitVec.getElem_signExtend,mask]
  by_cases lo : i < 32
  · simp [lo];rfl
  · rw [dif_neg lo,BitVec.msb_setWidth]
    split
    · rw [BitVec.getElem_allOnes];simp_all [BitVec.getLsbD_eq_getElem]
    · simp_all [BitVec.getLsbD_eq_getElem]

end Libp2p.ShellUdpSocket.ARM64.MacOS
