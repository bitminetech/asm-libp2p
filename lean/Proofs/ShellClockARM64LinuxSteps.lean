import Proofs.VarintLengthARM64
import Models.ShellClockARM64Linux
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellClock.ARM64.Linux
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
  | 6 => read (r64 s (.gpr 6)) 8 8
  | 7 => read (r64 s (.gpr 6)) 16 8
  | 14 => write (r64 s (.gpr 6)) 40
  | 16 => write (r64 s (.gpr 6)) 0
  | 22 => read (r64 s (.gpr 6)) 8 8
  | 23 => write (r64 s (.gpr 6)) 48
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  match i with
  | 0 => write (.gpr 6) (r64 s .x0)
  | 1 => write .x0 (1)
  | 2 => write .x1 ((r64 s (.gpr 6))+8)
  | 3 => write (.gpr 8) (113)
  | 4 => (program base).evalInst (.system false 0) s
  | 5 => s.setPC (if (r64 s .x0) = 0 then next else base+136)
  | 6 => write (.gpr 9) (s.mem.read64 ((r64 s (.gpr 6))+8))
  | 7 => write (.gpr 10) (s.mem.read64 ((r64 s (.gpr 6))+16))
  | 8 => write (.gpr 11) (16960)
  | 9 => write (.gpr 11) (((r64 s (.gpr 11)) &&& 18446744069414649855) ||| 983040)
  | 10 => write (.gpr 9) ((r64 s (.gpr 9)) * (r64 s (.gpr 11)))
  | 11 => write (.gpr 11) (1000)
  | 12 => write (.gpr 10) (if (r64 s (.gpr 11)) == 0#64 then 0#64 else (r64 s (.gpr 10)) / (r64 s (.gpr 11)))
  | 13 => write (.gpr 9) ((r64 s (.gpr 9))+(r64 s (.gpr 10)))
  | 14 => store (r64 s (.gpr 6)) 40 (.gpr 9)
  | 15 => write (.gpr 9) (if (r64 s (.gpr 11)) == 0#64 then 0#64 else (r64 s (.gpr 9)) / (r64 s (.gpr 11)))
  | 16 => store (r64 s (.gpr 6)) 0 (.gpr 9)
  | 17 => write .x0 (0)
  | 18 => write .x1 ((r64 s (.gpr 6))+8)
  | 19 => write (.gpr 8) (113)
  | 20 => (program base).evalInst (.system false 0) s
  | 21 => s.setPC (if (r64 s .x0) = 0 then next else base+136)
  | 22 => write (.gpr 9) (s.mem.read64 ((r64 s (.gpr 6))+8))
  | 23 => store (r64 s (.gpr 6)) 48 (.gpr 9)
  | 24 => write .x0 ((r64 s (.gpr 6))+8)
  | 25 => write .x1 (32)
  | 26 => write (.gpr 2) (0)
  | 27 => write (.gpr 8) (278)
  | 28 => (program base).evalInst (.system false 0) s
  | 29 => write (.gpr 9) (32)
  | 30 => write .x0 ((r64 s .x0)-(r64 s (.gpr 9)))
  | 31 => s.setPC (if (r64 s .x0) = 0 then next else base+136)
  | 32 => write .x0 (0)
  | 33 => s.setPC (r64 s .lr)
  | 34 => write .x0 (8)
  | 35 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 36 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.ShellClock.ARM64.Linux
