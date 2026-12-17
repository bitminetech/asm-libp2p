import Proofs.VarintLengthARM64
import Models.ShellClockARM64Windows
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellClock.ARM64.Windows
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
  | 6 => s.spAligned = true ∧ read s.sp 16 8
  | 10 => s.spAligned = true ∧ read s.sp 16 8
  | 11 => read (r64 s (.gpr 6)) 8 8
  | 12 => read (r64 s (.gpr 6)) 16 8
  | 21 => write (r64 s (.gpr 6)) 40
  | 24 => write (r64 s (.gpr 6)) 0
  | 27 => s.spAligned = true ∧ read s.sp 16 8
  | 28 => read (r64 s (.gpr 6)) 8 8
  | 37 => write (r64 s (.gpr 6)) 48
  | 47 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 3 => write .x0 ((r64 s .x0)+8)
  | 4 => (s.writeReg64 .lr next).setPC (base+213860)
  | 5 => s.setPC (if (r64 s .x0).setWidth 32 = 0#32 then base+184 else next)
  | 6 => write (.gpr 6) (s.mem.read64 (s.sp+16))
  | 7 => write .x0 ((r64 s (.gpr 6))+16)
  | 8 => (s.writeReg64 .lr next).setPC (base+213872)
  | 9 => s.setPC (if (r64 s .x0).setWidth 32 = 0#32 then base+184 else next)
  | 10 => write (.gpr 6) (s.mem.read64 (s.sp+16))
  | 11 => write (.gpr 9) (s.mem.read64 ((r64 s (.gpr 6))+8))
  | 12 => write (.gpr 10) (s.mem.read64 ((r64 s (.gpr 6))+16))
  | 13 => write (.gpr 11) (if (r64 s (.gpr 10)) == 0#64 then 0#64 else (r64 s (.gpr 9)) / (r64 s (.gpr 10)))
  | 14 => write (.gpr 12) ((r64 s (.gpr 9)) - (r64 s (.gpr 11)) * (r64 s (.gpr 10)))
  | 15 => write (.gpr 13) (16960)
  | 16 => write (.gpr 13) (((r64 s (.gpr 13)) &&& 18446744069414649855) ||| 983040)
  | 17 => write (.gpr 11) ((r64 s (.gpr 11)) * (r64 s (.gpr 13)))
  | 18 => write (.gpr 12) ((r64 s (.gpr 12)) * (r64 s (.gpr 13)))
  | 19 => write (.gpr 12) (if (r64 s (.gpr 10)) == 0#64 then 0#64 else (r64 s (.gpr 12)) / (r64 s (.gpr 10)))
  | 20 => write (.gpr 11) ((r64 s (.gpr 11))+(r64 s (.gpr 12)))
  | 21 => store (r64 s (.gpr 6)) 40 (.gpr 11)
  | 22 => write (.gpr 13) (1000)
  | 23 => write (.gpr 11) (if (r64 s (.gpr 13)) == 0#64 then 0#64 else (r64 s (.gpr 11)) / (r64 s (.gpr 13)))
  | 24 => store (r64 s (.gpr 6)) 0 (.gpr 11)
  | 25 => write .x0 ((r64 s (.gpr 6))+8)
  | 26 => (s.writeReg64 .lr next).setPC (base+213848)
  | 27 => write (.gpr 6) (s.mem.read64 (s.sp+16))
  | 28 => write (.gpr 9) (s.mem.read64 ((r64 s (.gpr 6))+8))
  | 29 => write (.gpr 10) (32768)
  | 30 => write (.gpr 10) (((r64 s (.gpr 10)) &&& 18446744069414649855) ||| 3577610240)
  | 31 => write (.gpr 10) (((r64 s (.gpr 10)) &&& 18446462603027808255) ||| 195567040856064)
  | 32 => write (.gpr 10) (((r64 s (.gpr 10)) &&& 281474976710655) ||| 116249165381500928)
  | 33 => write (.gpr 9) ((r64 s (.gpr 9))-(r64 s (.gpr 10)))
  | 34 => write (.gpr 10) (38528)
  | 35 => write (.gpr 10) (((r64 s (.gpr 10)) &&& 18446744069414649855) ||| 9961472)
  | 36 => write (.gpr 9) (if (r64 s (.gpr 10)) == 0#64 then 0#64 else (r64 s (.gpr 9)) / (r64 s (.gpr 10)))
  | 37 => store (r64 s (.gpr 6)) 48 (.gpr 9)
  | 38 => write .x0 (0)
  | 39 => write .x1 ((r64 s (.gpr 6))+8)
  | 40 => write (.gpr 2) (32)
  | 41 => write (.gpr 3) (2)
  | 42 => (s.writeReg64 .lr next).setPC (base+213536)
  | 43 => s.setPC (if (r64 s .x0).setWidth 32 = 0#32 then next else base+184)
  | 44 => write .x0 (0)
  | 45 => s.setPC (base+188)
  | 46 => write .x0 (8)
  | 47 =>
    let restored := (s.writeReg64 .sp (address s.sp 32)).writeReg64 .x29 (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 48 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 49 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg, BitVec.add_assoc] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3,execDataProc2, execCondSelect, ConditionHolds, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      VarintLength.ARM64.compareFlags, pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      BitVec.add_assoc, evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try rfl
  all_goals try rw [BitVec.neg_eq_not_add,BitVec.add_comm 1#64,BitVec.add_assoc]
  all_goals try rfl
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.neg_eq_not_add, BitVec.add_assoc,BitVec.add_comm]
  all_goals try rfl
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.neg_eq_not_add,
    BitVec.add_assoc, BitVec.add_comm]
  all_goals try rw [← BitVec.add_assoc,BitVec.add_comm 1#64,BitVec.add_assoc]

  all_goals
    have zz (v : BitVec 32) : (v.setWidth 64 = 0#64) ↔ v = 0#32 := by
      exact ⟨fun h => by simpa using congrArg (BitVec.setWidth 32) h, fun h => by rw [h]; rfl⟩
    try simp only [zz]
    split <;> rfl

end Libp2p.ShellClock.ARM64.Windows
