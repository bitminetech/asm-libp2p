import Proofs.VarintLengthARM64
import Models.ShellBindARM64Windows
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellBind.ARM64.Windows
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
  | 0 => s.spAligned = true ∧ write (s.sp - 208) 0 ∧ write (s.sp - 208) 8
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 4 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 8 => s.spAligned = true ∧ write (r64 s (.gpr 21)) 0 ∧ write (r64 s (.gpr 21)) 8
  | 9 => s.spAligned = true ∧ write (r64 s (.gpr 21)) 16 ∧ write (r64 s (.gpr 21)) 24
  | 10 => s.spAligned = true ∧ write (r64 s (.gpr 21)) 32 ∧ write (r64 s (.gpr 21)) 40
  | 11 => read (r64 s (.gpr 19)) 96 8
  | 15 => read (r64 s (.gpr 20)) 0 8
  | 21 => s.spAligned = true ∧ write s.sp 96
  | 24 => s.spAligned = true ∧ read s.sp 96 8
  | 34 => s.spAligned = true ∧ write s.sp 200
  | 42 => s.spAligned = true ∧ write s.sp 200
  | 50 => s.spAligned = true ∧ write s.sp 200
  | 60 => s.spAligned = true ∧ read s.sp 192 8
  | 65 => s.spAligned = true ∧ write s.sp 192
  | 76 => read (r64 s (.gpr 19)) 96 8
  | 77 => write (r64 s (.gpr 21)) 8
  | 80 => write (r64 s (.gpr 10)) 0
  | 82 => write (r64 s (.gpr 19)) 96
  | 90 => write (r64 s (.gpr 21)) 0
  | 92 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 93 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 94 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 95 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 208
  match i with
  | 0 => ((s.setMem (pair f 0 .x29 .lr)).writeReg64 .sp f).setPC next
  | 1 => write .x29 s.sp
  | 2 => (s.setMem (pair s.sp 16 (.gpr 19) (.gpr 20))).setPC next
  | 3 => (s.setMem (pair s.sp 32 (.gpr 21) (.gpr 22))).setPC next
  | 4 => (s.setMem (pair s.sp 48 (.gpr 23) (.gpr 24))).setPC next
  | 5 => write (.gpr 19) (r64 s .x0)
  | 6 => write (.gpr 20) (r64 s .x1)
  | 7 => write (.gpr 21) (r64 s (.gpr 2))
  | 8 => (s.setMem (pair (r64 s (.gpr 21)) 0 .xzr .xzr)).setPC next
  | 9 => (s.setMem (pair (r64 s (.gpr 21)) 16 .xzr .xzr)).setPC next
  | 10 => (s.setMem (pair (r64 s (.gpr 21)) 32 .xzr .xzr)).setPC next
  | 11 => write (.gpr 9) (s.mem.read64 ((r64 s (.gpr 19))+96))
  | 12 => write (.gpr 23) (10022)
  | 13 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 9)) 4)).setPC next
  | 14 => s.setPC (if s.pstate.c then base+360 else next)
  | 15 => write (.gpr 9) (s.mem.read64 (r64 s (.gpr 20)))
  | 16 => write .x0 (2)
  | 17 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 9)) 6)).setPC next
  | 18 => s.setPC (if !s.pstate.z then base+80 else next)
  | 19 => write .x0 (23)
  | 20 => write (.gpr 22) (r64 s .x0)
  | 21 => store s.sp 96 .x0
  | 22 => write .x0 (s.sp+96)
  | 23 => (s.writeReg64 .lr next).setPC (base-2320)
  | 24 => write .x0 (s.mem.read64 (s.sp+96))
  | 25 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next
  | 26 => s.setPC (if s.pstate.n != s.pstate.v then base+336 else next)
  | 27 => write (.gpr 24) (r64 s .x0)
  | 28 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 22)) 23)).setPC next
  | 29 => s.setPC (if !s.pstate.z then base+152 else next)
  | 30 => write .x0 (r64 s (.gpr 24))
  | 31 => write .x1 (41)
  | 32 => write (.gpr 2) (27)
  | 33 => write (.gpr 9) (1)
  | 34 => store s.sp 200 (.gpr 9)
  | 35 => write (.gpr 3) (s.sp+200)
  | 36 => write (.gpr 4) (4)
  | 37 => (s.writeReg64 .lr next).setPC (base+217556)
  | 38 => write .x0 (r64 s (.gpr 24))
  | 39 => write .x1 (65535)
  | 40 => write (.gpr 2) (4098)
  | 41 => write (.gpr 9) (4194304)
  | 42 => store s.sp 200 (.gpr 9)
  | 43 => write (.gpr 3) (s.sp+200)
  | 44 => write (.gpr 4) (4)
  | 45 => (s.writeReg64 .lr next).setPC (base+217556)
  | 46 => write .x0 (r64 s (.gpr 24))
  | 47 => write .x1 (65535)
  | 48 => write (.gpr 2) (4097)
  | 49 => write (.gpr 9) (4194304)
  | 50 => store s.sp 200 (.gpr 9)
  | 51 => write (.gpr 3) (s.sp+200)
  | 52 => write (.gpr 4) (4)
  | 53 => (s.writeReg64 .lr next).setPC (base+217556)
  | 54 => write .x0 (r64 s (.gpr 20))
  | 55 => write .x1 (s.sp+64)
  | 56 => write (.gpr 2) (s.sp+192)
  | 57 => (s.writeReg64 .lr next).setPC (base-2192)
  | 58 => write .x0 (r64 s (.gpr 24))
  | 59 => write .x1 (s.sp+64)
  | 60 => write (.gpr 2) (s.mem.read64 (s.sp+192))
  | 61 => (s.writeReg64 .lr next).setPC (base+217448)
  | 62 => (s.setPState ((AddWithCarry32 ((r64 s .x0).setWidth 32) (~~~(0#32)) true).2)).setPC next
  | 63 => s.setPC (if !s.pstate.z then base+344 else next)
  | 64 => write (.gpr 9) (128)
  | 65 => store s.sp 192 (.gpr 9)
  | 66 => write .x0 (r64 s (.gpr 24))
  | 67 => write .x1 (s.sp+64)
  | 68 => write (.gpr 2) (s.sp+192)
  | 69 => (s.writeReg64 .lr next).setPC (base+217472)
  | 70 => (s.setPState ((AddWithCarry32 ((r64 s .x0).setWidth 32) (~~~(0#32)) true).2)).setPC next
  | 71 => s.setPC (if !s.pstate.z then base+344 else next)
  | 72 => write .x0 (s.sp+64)
  | 73 => write .x1 (s.sp+192)
  | 74 => write (.gpr 2) ((r64 s (.gpr 21))+16)
  | 75 => (s.writeReg64 .lr next).setPC (base-2080)
  | 76 => write (.gpr 9) (s.mem.read64 ((r64 s (.gpr 19))+96))
  | 77 => store (r64 s (.gpr 21)) 8 (.gpr 9)
  | 78 => write (.gpr 10) ((r64 s (.gpr 19))+104)
  | 79 => write (.gpr 10) ((r64 s (.gpr 10))+((r64 s (.gpr 9)) <<< 3))
  | 80 => store (r64 s (.gpr 10)) 0 (.gpr 24)
  | 81 => write (.gpr 9) ((r64 s (.gpr 9))+1)
  | 82 => store (r64 s (.gpr 19)) 96 (.gpr 9)
  | 83 => s.setPC (base+364)
  | 84 => write (.gpr 23) (-(r64 s .x0))
  | 85 => s.setPC (base+360)
  | 86 => (s.writeReg64 .lr next).setPC (base+217352)
  | 87 => write (.gpr 23) (((r64 s .x0).setWidth 32).setWidth 64)
  | 88 => write .x0 (r64 s (.gpr 24))
  | 89 => (s.writeReg64 .lr next).setPC (base+217400)
  | 90 => store (r64 s (.gpr 21)) 0 (.gpr 23)
  | 91 => write .x0 (0)
  | 92 => ((s.writeReg64 (.gpr 23) (s.mem.read64 (address s.sp 48))).writeReg64 (.gpr 24) (s.mem.read64 (address s.sp 56))).setPC next
  | 93 => ((s.writeReg64 (.gpr 21) (s.mem.read64 (address s.sp 32))).writeReg64 (.gpr 22) (s.mem.read64 (address s.sp 40))).setPC next
  | 94 => ((s.writeReg64 (.gpr 19) (s.mem.read64 (address s.sp 16))).writeReg64 (.gpr 20) (s.mem.read64 (address s.sp 24))).setPC next
  | 95 =>
    let restored := (s.writeReg64 .sp (address s.sp 208)).writeReg64 .x29 (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 96 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 97 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals try rw [BitVec.neg_eq_not_add]
  all_goals try congr 1 <;> ac_rfl
  all_goals try split <;> rename_i h <;> simp [h]

end Libp2p.ShellBind.ARM64.Windows
