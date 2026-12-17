import Proofs.VarintLengthARM64
import Models.ShellDropARM64Linux
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellDrop.ARM64.Linux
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
  | 0 => read (r64 s .x1) 0 8
  | 1 => read (r64 s .x1) 8 8
  | 2 => read (r64 s .x1) 16 8
  | 8 => read (r64 s .x0) 8 8
  | 9 => read (r64 s (.gpr 2)) 0 8
  | 10 => read (r64 s .x0) 0 8
  | 13 => write (r64 s .x1) 16
  | 14 => write (r64 s (.gpr 4)) 0
  | 16 => write (r64 s (.gpr 4)) 8
  | 17 => write (r64 s (.gpr 4)) 16
  | 18 => write (r64 s (.gpr 4)) 24
  | 20 => write (r64 s .x0) 0
  | 21 => write (r64 s .x0) 16
  | 22 => write (r64 s .x0) 24
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  match i with
  | 0 => write (.gpr 3) (s.mem.read64 (r64 s .x1))
  | 1 => write (.gpr 4) (s.mem.read64 ((r64 s .x1)+8))
  | 2 => write (.gpr 5) (s.mem.read64 ((r64 s .x1)+16))
  | 3 => write (.gpr 6) (32)
  | 4 => write (.gpr 4) ((r64 s (.gpr 4))+(r64 s (.gpr 5)))
  | 5 => write (.gpr 3) ((r64 s (.gpr 3))-(r64 s (.gpr 4)))
  | 6 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 3)) (r64 s (.gpr 6)))).setPC next
  | 7 => s.setPC (if s.pstate.c then next else base+112)
  | 8 => write (.gpr 7) (s.mem.read64 ((r64 s .x0)+8))
  | 9 => write (.gpr 2) (s.mem.read64 (r64 s (.gpr 2)))
  | 10 => write (.gpr 8) (s.mem.read64 (r64 s .x0))
  | 11 => write (.gpr 4) ((r64 s .x1)+(r64 s (.gpr 4)))
  | 12 => write (.gpr 5) ((r64 s (.gpr 5))+(r64 s (.gpr 6)))
  | 13 => store (r64 s .x1) 16 (.gpr 5)
  | 14 => store (r64 s (.gpr 4)) 0 (.gpr 6)
  | 15 => write (.gpr 6) (6)
  | 16 => store (r64 s (.gpr 4)) 8 (.gpr 6)
  | 17 => store (r64 s (.gpr 4)) 16 (.gpr 7)
  | 18 => store (r64 s (.gpr 4)) 24 (.gpr 2)
  | 19 => write (.gpr 6) (-1)
  | 20 => store (r64 s .x0) 0 (.gpr 6)
  | 21 => store (r64 s .x0) 16 .xzr
  | 22 => store (r64 s .x0) 24 .xzr
  | 23 => write .x0 (r64 s (.gpr 8))
  | 24 => write (.gpr 8) (57)
  | 25 => (program base).evalInst (.system false 0) s
  | 26 => write .x0 (0)
  | 27 => s.setPC (r64 s .lr)
  | 28 => write .x0 (1)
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
      VarintLength.ARM64.compareFlags, pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      BitVec.add_assoc, evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try rfl
  all_goals try rw [BitVec.neg_eq_not_add,BitVec.add_comm 1#64,BitVec.add_assoc]
  all_goals try rfl
  all_goals try split <;> simp_all
  all_goals apply congrArg (s.regs.write _)
  all_goals simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.neg_eq_not_add,
    BitVec.add_assoc, BitVec.add_comm]
  all_goals rw [← BitVec.add_assoc,BitVec.add_comm 1#64,BitVec.add_assoc]

end Libp2p.ShellDrop.ARM64.Linux
