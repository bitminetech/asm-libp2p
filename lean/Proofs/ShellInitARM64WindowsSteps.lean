import Proofs.VarintLengthARM64
import Models.ShellInitARM64Windows
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellInit.ARM64.Windows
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
  | 0 => s.spAligned = true ∧ write (s.sp - 80) 0 ∧ write (s.sp - 80) 8
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 7 => s.spAligned = true ∧ read s.sp 16 8
  | 8 => read (r64 s .x1) 0 8
  | 9 => s.spAligned = true ∧ read s.sp 32 8
  | 15 => write (r64 s (.gpr 6)) 0
  | 19 => s.spAligned = true ∧ read s.sp 40 8
  | 20 => s.spAligned = true ∧ read s.sp 48 8
  | 21 => s.spAligned = true ∧ read s.sp 56 8
  | 22 => s.spAligned = true ∧ read s.sp 64 8
  | 23 => s.spAligned = true ∧ read s.sp 72 8
  | 24 => write (r64 s .x1) 8
  | 25 => write (r64 s .x1) 16
  | 26 => write (r64 s .x1) 24
  | 27 => write (r64 s .x1) 32
  | 28 => write (r64 s .x1) 80
  | 29 => write (r64 s .x1) 88
  | 30 => write (r64 s .x1) 96
  | 32 => write (r64 s (.gpr 6)) 0
  | 33 => write (r64 s (.gpr 6)) 16
  | 34 => write (r64 s (.gpr 6)) 24
  | 38 => write (r64 s .x1) 72
  | 41 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 80
  match i with
  | 0 => ((s.setMem (pair f 0 .x29 .lr)).writeReg64 .sp f).setPC next
  | 1 => write .x29 s.sp
  | 2 => store s.sp 16 .x1
  | 3 => write .x1 (s.sp+32)
  | 4 => (s.writeReg64 .lr next).setPC (base-240)
  | 5 => s.setPC (if (r64 s .x0) = 0 then next else base+164)
  | 6 => write .x0 (1)
  | 7 => write .x1 (s.mem.read64 (s.sp+16))
  | 8 => write (.gpr 2) (s.mem.read64 (r64 s .x1))
  | 9 => write (.gpr 3) (s.mem.read64 (s.sp+32))
  | 10 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 2)) (r64 s (.gpr 3)))).setPC next
  | 11 => s.setPC (if s.pstate.c then next else base+164)
  | 12 => write (.gpr 5) (-1)
  | 13 => write (.gpr 6) ((r64 s .x1)+40)
  | 14 => write (.gpr 7) (28)
  | 15 => store (r64 s (.gpr 6)) 0 (.gpr 5)
  | 16 => write (.gpr 6) ((r64 s (.gpr 6))+8)
  | 17 => write (.gpr 7) ((r64 s (.gpr 7))-1)
  | 18 => s.setPC (if (r64 s (.gpr 7)) = 0 then next else base+60)
  | 19 => write (.gpr 7) (s.mem.read64 (s.sp+40))
  | 20 => write (.gpr 2) (s.mem.read64 (s.sp+48))
  | 21 => write (.gpr 4) (s.mem.read64 (s.sp+56))
  | 22 => write (.gpr 3) (s.mem.read64 (s.sp+64))
  | 23 => write (.gpr 6) (s.mem.read64 (s.sp+72))
  | 24 => store (r64 s .x1) 8 (.gpr 7)
  | 25 => store (r64 s .x1) 16 (.gpr 2)
  | 26 => store (r64 s .x1) 24 (.gpr 4)
  | 27 => store (r64 s .x1) 32 .xzr
  | 28 => store (r64 s .x1) 80 (.gpr 3)
  | 29 => store (r64 s .x1) 88 (.gpr 6)
  | 30 => store (r64 s .x1) 96 .xzr
  | 31 => write (.gpr 6) ((r64 s .x1)+(r64 s (.gpr 6)))
  | 32 => store (r64 s (.gpr 6)) 0 (.gpr 5)
  | 33 => store (r64 s (.gpr 6)) 16 .xzr
  | 34 => store (r64 s (.gpr 6)) 24 .xzr
  | 35 => write (.gpr 6) ((r64 s (.gpr 6))+(r64 s (.gpr 4)))
  | 36 => write (.gpr 7) ((r64 s (.gpr 7))-1)
  | 37 => s.setPC (if (r64 s (.gpr 7)) = 0 then next else base+128)
  | 38 => store (r64 s .x1) 72 .xzr
  | 39 => write .x0 (r64 s .x1)
  | 40 => (s.writeReg64 .lr next).setPC (base-1328)
  | 41 =>
    let restored := (s.writeReg64 .sp (address s.sp 80)).writeReg64 .x29 (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 42 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 43 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc,BitVec.add_comm]
  all_goals try simp [← BitVec.add_assoc]
  all_goals try split <;> rename_i h <;> simp [h]

end Libp2p.ShellInit.ARM64.Windows
