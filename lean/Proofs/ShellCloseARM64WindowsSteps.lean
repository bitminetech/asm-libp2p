import Proofs.VarintLengthARM64
import Models.ShellCloseARM64Windows
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellClose.ARM64.Windows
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
  | 0 => s.spAligned = true ∧ write (s.sp - 48) 0 ∧ write (s.sp - 48) 8
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => write (r64 s .x0) 32
  | 4 => write (r64 s .x0) 96
  | 8 => read (r64 s (.gpr 6)) 0 8
  | 10 => write (r64 s (.gpr 6)) 0
  | 17 => write (r64 s (.gpr 6)) 16
  | 21 => s.spAligned = true ∧ write s.sp 24
  | 22 => s.spAligned = true ∧ write s.sp 32
  | 23 => s.spAligned = true ∧ write s.sp 40
  | 25 => s.spAligned = true ∧ read s.sp 24 8
  | 26 => s.spAligned = true ∧ read s.sp 32 8
  | 27 => s.spAligned = true ∧ read s.sp 40 8
  | 30 => s.spAligned = true ∧ read s.sp 16 8
  | 32 => read (r64 s .x0) 88 8
  | 34 => read (r64 s .x0) 8 8
  | 35 => read (r64 s .x0) 24 8
  | 39 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 48
  match i with
  | 0 => ((s.setMem (pair f 0 .x29 .lr)).writeReg64 .sp f).setPC next
  | 1 => write .x29 s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store (r64 s .x0) 32 .xzr
  | 4 => store (r64 s .x0) 96 .xzr
  | 5 => write (.gpr 6) ((r64 s .x0)+40)
  | 6 => write (.gpr 7) (24)
  | 7 => write (.gpr 4) (0)
  | 8 => write .x0 (s.mem.read64 (r64 s (.gpr 6)))
  | 9 => write (.gpr 5) (-1)
  | 10 => store (r64 s (.gpr 6)) 0 (.gpr 5)
  | 11 => s.setPC (if (r64 s (.gpr 4)) = 0 then next else base+68)
  | 12 => write (.gpr 6) ((r64 s (.gpr 6))+8)
  | 13 => write (.gpr 5) ((r64 s (.gpr 7))-21)
  | 14 => s.setPC (if (r64 s (.gpr 5)) = 0 then next else base+76)
  | 15 => write (.gpr 6) ((r64 s (.gpr 6))+32)
  | 16 => s.setPC (base+76)
  | 17 => store (r64 s (.gpr 6)) 16 .xzr
  | 18 => write (.gpr 6) ((r64 s (.gpr 6))+(r64 s (.gpr 4)))
  | 19 => write (.gpr 5) ((r64 s .x0)+1)
  | 20 => s.setPC (if (r64 s (.gpr 5)) = 0 then base+112 else next)
  | 21 => store s.sp 24 (.gpr 6)
  | 22 => store s.sp 32 (.gpr 7)
  | 23 => store s.sp 40 (.gpr 4)
  | 24 => (s.writeReg64 .lr next).setPC (base+213816)
  | 25 => write (.gpr 6) (s.mem.read64 (s.sp+24))
  | 26 => write (.gpr 7) (s.mem.read64 (s.sp+32))
  | 27 => write (.gpr 4) (s.mem.read64 (s.sp+40))
  | 28 => write (.gpr 7) ((r64 s (.gpr 7))-1)
  | 29 => s.setPC (if (r64 s (.gpr 7)) = 0 then next else base+32)
  | 30 => write .x0 (s.mem.read64 (s.sp+16))
  | 31 => s.setPC (if (r64 s (.gpr 4)) = 0 then next else base+148)
  | 32 => write (.gpr 6) (s.mem.read64 ((r64 s .x0)+88))
  | 33 => write (.gpr 6) ((r64 s .x0)+(r64 s (.gpr 6)))
  | 34 => write (.gpr 7) (s.mem.read64 ((r64 s .x0)+8))
  | 35 => write (.gpr 4) (s.mem.read64 ((r64 s .x0)+24))
  | 36 => s.setPC (base+32)
  | 37 => (s.writeReg64 .lr next).setPC (base-6528)
  | 38 => write .x0 (0)
  | 39 =>
    let restored := (s.writeReg64 .sp (address s.sp 48)).writeReg64 .x29 (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 40 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 41 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.ShellClose.ARM64.Windows
