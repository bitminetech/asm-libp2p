import Proofs.VarintLengthARM64
import Models.ShellUdpReadARM64Windows
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ShellUdpRead.ARM64.Windows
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
  | 7 => read (r64 s (.gpr 2)) 0 8
  | 9 => read ((r64 s (.gpr 9))+((r64 s (.gpr 21)) <<< 3)) 0 8
  | 10 => s.spAligned = true ∧ read (r64 s (.gpr 20)) 0 8 ∧ read (r64 s (.gpr 20)) 8 8
  | 11 => read (r64 s (.gpr 20)) 16 8
  | 19 => s.spAligned = true ∧ write s.sp 192
  | 39 => s.spAligned = true ∧ write (r64 s (.gpr 23)) 0 ∧ write (r64 s (.gpr 23)) 8
  | 40 => write (r64 s (.gpr 23)) 16
  | 41 => write (r64 s (.gpr 23)) 56
  | 42 => read (r64 s (.gpr 20)) 16 8
  | 44 => write (r64 s (.gpr 20)) 16
  | 47 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 48 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 49 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 50 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 7 => write (.gpr 21) (s.mem.read64 (r64 s (.gpr 2)))
  | 8 => write (.gpr 9) ((r64 s (.gpr 19))+104)
  | 9 => write (.gpr 22) (s.mem.read64 ((r64 s (.gpr 9))+((r64 s (.gpr 21)) <<< 3)))
  | 10 => ((s.writeReg64 (.gpr 9) (s.mem.read64 (address (r64 s (.gpr 20)) 0))).writeReg64 (.gpr 10) (s.mem.read64 (address (r64 s (.gpr 20)) 8))).setPC next
  | 11 => write (.gpr 11) (s.mem.read64 ((r64 s (.gpr 20))+16))
  | 12 => write (.gpr 9) ((r64 s (.gpr 9))-(r64 s (.gpr 10)))
  | 13 => write (.gpr 9) ((r64 s (.gpr 9))-(r64 s (.gpr 11)))
  | 14 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s (.gpr 9)) 2112)).setPC next
  | 15 => s.setPC (if !s.pstate.c then base+184 else next)
  | 16 => write (.gpr 23) ((r64 s (.gpr 20))+(r64 s (.gpr 10)))
  | 17 => write (.gpr 23) ((r64 s (.gpr 23))+(r64 s (.gpr 11)))
  | 18 => write (.gpr 9) (128)
  | 19 => store s.sp 192 (.gpr 9)
  | 20 => write .x0 (r64 s (.gpr 22))
  | 21 => write .x1 ((r64 s (.gpr 23))+64)
  | 22 => write (.gpr 2) (2048)
  | 23 => write (.gpr 4) (s.sp+64)
  | 24 => write (.gpr 5) (s.sp+192)
  | 25 => write (.gpr 3) (0)
  | 26 => (s.writeReg64 .lr next).setPC (base+216960)
  | 27 => write .x0 (evalBitfield .W64 .SBFM (r64 s .x0) (r64 s .x0) 0 31)
  | 28 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 2048)).setPC next
  | 29 => s.setPC (if s.pstate.c && !s.pstate.z then base+184 else next)
  | 30 => write (.gpr 24) (r64 s .x0)
  | 31 => write .x0 (s.sp+64)
  | 32 => write .x1 (s.sp+192)
  | 33 => write (.gpr 2) ((r64 s (.gpr 23))+24)
  | 34 => (s.writeReg64 .lr next).setPC (base-2640)
  | 35 => s.setPC (if (r64 s .x0) = 0 then next else base+184)
  | 36 => write (.gpr 10) ((r64 s (.gpr 24))+71)
  | 37 => write (.gpr 10) ((r64 s (.gpr 10)) &&& 0xfffffffffffffff8)
  | 38 => write (.gpr 11) (24)
  | 39 => (s.setMem (pair (r64 s (.gpr 23)) 0 (.gpr 10) (.gpr 11))).setPC next
  | 40 => store (r64 s (.gpr 23)) 16 (.gpr 21)
  | 41 => store (r64 s (.gpr 23)) 56 (.gpr 24)
  | 42 => write (.gpr 11) (s.mem.read64 ((r64 s (.gpr 20))+16))
  | 43 => write (.gpr 11) ((r64 s (.gpr 11))+(r64 s (.gpr 10)))
  | 44 => store (r64 s (.gpr 20)) 16 (.gpr 11)
  | 45 => s.setPC (base+40)
  | 46 => write .x0 (0)
  | 47 => ((s.writeReg64 (.gpr 23) (s.mem.read64 (address s.sp 48))).writeReg64 (.gpr 24) (s.mem.read64 (address s.sp 56))).setPC next
  | 48 => ((s.writeReg64 (.gpr 21) (s.mem.read64 (address s.sp 32))).writeReg64 (.gpr 22) (s.mem.read64 (address s.sp 40))).setPC next
  | 49 => ((s.writeReg64 (.gpr 19) (s.mem.read64 (address s.sp 16))).writeReg64 (.gpr 20) (s.mem.read64 (address s.sp 24))).setPC next
  | 50 =>
    let restored := (s.writeReg64 .sp (address s.sp 208)).writeReg64 .x29 (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 51 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 52 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.ShellUdpRead.ARM64.Windows
