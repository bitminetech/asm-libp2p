import Proofs.VarintLengthARM64
import Models.ShellFlushARM64MacOS
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellFlush.ARM64.MacOS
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
  | 0 => s.spAligned = true ∧ write (s.sp - 144) 0 ∧ write (s.sp - 144) 8
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 4 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 7 => read (r64 s (.gpr 19)) 24 8
  | 9 => s.spAligned = true ∧ read (r64 s (.gpr 20)) 0 8 ∧ read (r64 s (.gpr 20)) 8 8
  | 10 => read (r64 s (.gpr 20)) 16 8
  | 18 => read (r64 s (.gpr 19)) 0 8
  | 27 => read (r64 s .x0) 0 4
  | 40 => s.spAligned = true ∧ write (r64 s .x0) 0 ∧ write (r64 s .x0) 8
  | 41 => s.spAligned = true ∧ write (r64 s .x0) 16 ∧ write (r64 s .x0) 24
  | 43 => s.spAligned = true ∧ write (r64 s .x0) 32 ∧ write (r64 s .x0) 40
  | 47 => write (r64 s (.gpr 19)) 24
  | 50 => read (r64 s (.gpr 19)) 8 8
  | 52 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 53 => s.spAligned = true ∧ write s.sp 112
  | 63 => s.spAligned = true ∧ write s.sp 96
  | 67 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 68 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 69 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 70 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 144
  match i with
  | 0 => ((s.setMem (pair f 0 .x29 .lr)).writeReg64 .sp f).setPC next
  | 1 => write .x29 s.sp
  | 2 => (s.setMem (pair s.sp 16 (.gpr 19) (.gpr 20))).setPC next
  | 3 => (s.setMem (pair s.sp 32 (.gpr 21) (.gpr 22))).setPC next
  | 4 => (s.setMem (pair s.sp 48 (.gpr 23) (.gpr 24))).setPC next
  | 5 => write (.gpr 19) (r64 s .x0)
  | 6 => write (.gpr 20) (r64 s .x1)
  | 7 => write (.gpr 22) (s.mem.read64 ((r64 s (.gpr 19))+24))
  | 8 => s.setPC (if (r64 s (.gpr 22)) = 0 then base+264 else next)
  | 9 => ((s.writeReg64 (.gpr 9) (s.mem.read64 (address (r64 s (.gpr 20)) 0))).writeReg64 (.gpr 10) (s.mem.read64 (address (r64 s (.gpr 20)) 8))).setPC next
  | 10 => write (.gpr 11) (s.mem.read64 ((r64 s (.gpr 20))+16))
  | 11 => write (.gpr 9) ((r64 s (.gpr 9))-(r64 s (.gpr 10)))
  | 12 => write (.gpr 9) ((r64 s (.gpr 9))-(r64 s (.gpr 11)))
  | 13 => write .x0 (1)
  | 14 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 9)) 64)).setPC next
  | 15 => s.setPC (if !s.pstate.c then base+268 else next)
  | 16 => write (.gpr 21) (0)
  | 17 => write (.gpr 23) (0)
  | 18 => write .x0 (s.mem.read64 (r64 s (.gpr 19)))
  | 19 => write .x1 ((r64 s (.gpr 19))+32)
  | 20 => write .x1 ((r64 s .x1)+(r64 s (.gpr 21)))
  | 21 => write (.gpr 2) ((r64 s (.gpr 22))-(r64 s (.gpr 21)))
  | 22 => write (.gpr 3) (128)
  | 23 => (s.writeReg64 .lr next).setPC (base+288)
  | 24 => (s.setPState ((AddWithCarry64 (r64 s .x0) 1 false).2)).setPC next
  | 25 => s.setPC (if !s.pstate.z then base+116 else next)
  | 26 => (s.writeReg64 .lr next).setPC (base+292)
  | 27 => write (.gpr 0) ((s.mem.read32 (r64 s .x0)).setWidth 64)
  | 28 => write .x0 (-(r64 s .x0))
  | 29 => (s.setPState ((AddWithCarry64 (r64 s .x0) 35 false).2)).setPC next
  | 30 => s.setPC (if s.pstate.z then base+148 else next)
  | 31 => s.setPC (if (r64 s .x0) = 0 then base+148 else next)
  | 32 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) (r64 s (.gpr 22)))).setPC next
  | 33 => s.setPC (if s.pstate.c && !s.pstate.z then base+232 else next)
  | 34 => write (.gpr 21) ((r64 s (.gpr 21))+(r64 s .x0))
  | 35 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 21)) (r64 s (.gpr 22)))).setPC next
  | 36 => s.setPC (if !s.pstate.z then base+72 else next)
  | 37 => s.setPC (if (r64 s (.gpr 21)) = 0 then base+264 else next)
  | 38 => write .x0 (s.sp+96)
  | 39 => write (.gpr 9) (1)
  | 40 => (s.setMem (pair (r64 s .x0) 0 (.gpr 9) .xzr)).setPC next
  | 41 => (s.setMem (pair (r64 s .x0) 16 (.gpr 22) (.gpr 21))).setPC next
  | 42 => write (.gpr 22) ((r64 s (.gpr 22))-(r64 s (.gpr 21)))
  | 43 => (s.setMem (pair (r64 s .x0) 32 .xzr (.gpr 22))).setPC next
  | 44 => write .x1 (r64 s .x0)
  | 45 => write (.gpr 2) ((r64 s (.gpr 19))+32)
  | 46 => (s.writeReg64 .lr next).setPC (base+304)
  | 47 => store (r64 s (.gpr 19)) 24 (.gpr 22)
  | 48 => write .x0 (r64 s (.gpr 20))
  | 49 => write .x1 (5)
  | 50 => write (.gpr 2) (s.mem.read64 ((r64 s (.gpr 19))+8))
  | 51 => write (.gpr 3) (r64 s (.gpr 21))
  | 52 => (s.setMem (pair s.sp 96 .x1 (.gpr 2))).setPC next
  | 53 => store s.sp 112 (.gpr 3)
  | 54 => write .x1 (s.sp+96)
  | 55 => (s.writeReg64 .lr next).setPC (base-240)
  | 56 => s.setPC (if (r64 s (.gpr 23)) = 0 then base+264 else next)
  | 57 => s.setPC (base+240)
  | 58 => write (.gpr 23) (-(r64 s .x0))
  | 59 => s.setPC (if (r64 s (.gpr 21)) = 0 then next else base+192)
  | 60 => write .x0 (r64 s (.gpr 19))
  | 61 => write .x1 (r64 s (.gpr 20))
  | 62 => write (.gpr 2) (r64 s (.gpr 23))
  | 63 => store s.sp 96 (.gpr 2)
  | 64 => write (.gpr 2) (s.sp+96)
  | 65 => (s.writeReg64 .lr next).setPC (base-144)
  | 66 => write .x0 (0)
  | 67 => ((s.writeReg64 (.gpr 23) (s.mem.read64 (address s.sp 48))).writeReg64 (.gpr 24) (s.mem.read64 (address s.sp 56))).setPC next
  | 68 => ((s.writeReg64 (.gpr 21) (s.mem.read64 (address s.sp 32))).writeReg64 (.gpr 22) (s.mem.read64 (address s.sp 40))).setPC next
  | 69 => ((s.writeReg64 (.gpr 19) (s.mem.read64 (address s.sp 16))).writeReg64 (.gpr 20) (s.mem.read64 (address s.sp 24))).setPC next
  | 70 =>
    let restored := (s.writeReg64 .sp (address s.sp 144)).writeReg64 .x29 (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 71 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 72 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.ShellFlush.ARM64.MacOS
