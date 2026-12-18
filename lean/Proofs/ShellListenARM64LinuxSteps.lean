import Proofs.VarintLengthARM64
import Models.ShellListenARM64Linux
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellListen.ARM64.Linux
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
  | 10 => write (r64 s (.gpr 21)) 32
  | 11 => read (r64 s (.gpr 19)) 32 8
  | 15 => read (r64 s (.gpr 20)) 0 8
  | 33 => s.spAligned = true ∧ write s.sp 200
  | 44 => s.spAligned = true ∧ write s.sp 200
  | 55 => s.spAligned = true ∧ read s.sp 192 8
  | 67 => s.spAligned = true ∧ write s.sp 192
  | 79 => read (r64 s (.gpr 19)) 32 8
  | 82 => write (r64 s (.gpr 10)) 0
  | 84 => write (r64 s (.gpr 19)) 32
  | 92 => write (r64 s (.gpr 21)) 0
  | 94 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 95 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 96 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 97 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 10 => store (r64 s (.gpr 21)) 32 .xzr
  | 11 => write (.gpr 9) (s.mem.read64 ((r64 s (.gpr 19))+32))
  | 12 => write (.gpr 23) (22)
  | 13 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 9)) 4)).setPC next
  | 14 => s.setPC (if s.pstate.c then base+368 else next)
  | 15 => write (.gpr 9) (s.mem.read64 (r64 s (.gpr 20)))
  | 16 => write .x0 (2)
  | 17 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 9)) 6)).setPC next
  | 18 => s.setPC (if !s.pstate.z then base+80 else next)
  | 19 => write .x0 (10)
  | 20 => write (.gpr 22) (r64 s .x0)
  | 21 => write .x1 (2049)
  | 22 => write .x1 (((r64 s .x1) &&& 18446744069414649855) ||| 524288)
  | 23 => write (.gpr 2) (0)
  | 24 => write (.gpr 8) (198)
  | 25 => (program base).evalInst (.system false 0) s
  | 26 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next
  | 27 => s.setPC (if s.pstate.n != s.pstate.v then base+344 else next)
  | 28 => write (.gpr 24) (r64 s .x0)
  | 29 => write .x0 (r64 s (.gpr 24))
  | 30 => write .x1 (1)
  | 31 => write (.gpr 2) (2)
  | 32 => write (.gpr 9) (1)
  | 33 => store s.sp 200 (.gpr 9)
  | 34 => write (.gpr 3) (s.sp+200)
  | 35 => write (.gpr 4) (4)
  | 36 => write (.gpr 8) (208)
  | 37 => (program base).evalInst (.system false 0) s
  | 38 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 22)) 10)).setPC next
  | 39 => s.setPC (if !s.pstate.z then base+196 else next)
  | 40 => write .x0 (r64 s (.gpr 24))
  | 41 => write .x1 (41)
  | 42 => write (.gpr 2) (26)
  | 43 => write (.gpr 9) (1)
  | 44 => store s.sp 200 (.gpr 9)
  | 45 => write (.gpr 3) (s.sp+200)
  | 46 => write (.gpr 4) (4)
  | 47 => write (.gpr 8) (208)
  | 48 => (program base).evalInst (.system false 0) s
  | 49 => write .x0 (r64 s (.gpr 20))
  | 50 => write .x1 (s.sp+64)
  | 51 => write (.gpr 2) (s.sp+192)
  | 52 => (s.writeReg64 .lr next).setPC (base-1568)
  | 53 => write .x0 (r64 s (.gpr 24))
  | 54 => write .x1 (s.sp+64)
  | 55 => write (.gpr 2) (s.mem.read64 (s.sp+192))
  | 56 => write (.gpr 8) (200)
  | 57 => (program base).evalInst (.system false 0) s
  | 58 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next
  | 59 => s.setPC (if s.pstate.n != s.pstate.v then base+352 else next)
  | 60 => write .x0 (r64 s (.gpr 24))
  | 61 => write .x1 (1024)
  | 62 => write (.gpr 8) (201)
  | 63 => (program base).evalInst (.system false 0) s
  | 64 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next
  | 65 => s.setPC (if s.pstate.n != s.pstate.v then base+352 else next)
  | 66 => write (.gpr 9) (128)
  | 67 => store s.sp 192 (.gpr 9)
  | 68 => write .x0 (r64 s (.gpr 24))
  | 69 => write .x1 (s.sp+64)
  | 70 => write (.gpr 2) (s.sp+192)
  | 71 => write (.gpr 8) (204)
  | 72 => (program base).evalInst (.system false 0) s
  | 73 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next
  | 74 => s.setPC (if s.pstate.n != s.pstate.v then base+352 else next)
  | 75 => write .x0 (s.sp+64)
  | 76 => write .x1 (s.sp+192)
  | 77 => write (.gpr 2) ((r64 s (.gpr 21))+8)
  | 78 => (s.writeReg64 .lr next).setPC (base-1456)
  | 79 => write (.gpr 9) (s.mem.read64 ((r64 s (.gpr 19))+32))
  | 80 => write (.gpr 10) ((r64 s (.gpr 19))+40)
  | 81 => write (.gpr 10) ((r64 s (.gpr 10))+((r64 s (.gpr 9)) <<< 3))
  | 82 => store (r64 s (.gpr 10)) 0 (.gpr 24)
  | 83 => write (.gpr 9) ((r64 s (.gpr 9))+1)
  | 84 => store (r64 s (.gpr 19)) 32 (.gpr 9)
  | 85 => s.setPC (base+372)
  | 86 => write (.gpr 23) (-(r64 s .x0))
  | 87 => s.setPC (base+368)
  | 88 => write (.gpr 23) (-(r64 s .x0))
  | 89 => write .x0 (r64 s (.gpr 24))
  | 90 => write (.gpr 8) (57)
  | 91 => (program base).evalInst (.system false 0) s
  | 92 => store (r64 s (.gpr 21)) 0 (.gpr 23)
  | 93 => write .x0 (0)
  | 94 => ((s.writeReg64 (.gpr 23) (s.mem.read64 (address s.sp 48))).writeReg64 (.gpr 24) (s.mem.read64 (address s.sp 56))).setPC next
  | 95 => ((s.writeReg64 (.gpr 21) (s.mem.read64 (address s.sp 32))).writeReg64 (.gpr 22) (s.mem.read64 (address s.sp 40))).setPC next
  | 96 => ((s.writeReg64 (.gpr 19) (s.mem.read64 (address s.sp 16))).writeReg64 (.gpr 20) (s.mem.read64 (address s.sp 24))).setPC next
  | 97 =>
    let restored := (s.writeReg64 .sp (address s.sp 208)).writeReg64 .x29 (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 98 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 99 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.ShellListen.ARM64.Linux
