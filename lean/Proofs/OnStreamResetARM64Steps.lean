import Proofs.OnStreamCloseARM64Steps
import Models.OnStreamResetARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.OnStreamReset.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp - 32) 0 ∧ write (s.sp - 32) 8
  | 1 | 23 => s.spAligned = true
  | 2 => read (r64 s .x1) 16 8
  | 4 => read (r64 s .x0) 1320 8
  | 8 => read (r64 s .x0) 1312 8
  | 11 => read (r64 s .x3) 0 8
  | 17 => read (r64 s .x3) 32 8
  | 20 => read (r64 s .x3) 24 8
  | 22 => s.spAligned = true ∧ write s.sp 16
  | 26 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 32
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => load .x4 (r64 s .x1) 16
  | 3 => write .x5 (Slot.low32 (r64 s .x4))
  | 4 => load .x6 (r64 s .x0) 1320
  | 5 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x6))).setPC next
  | 6 => if s.pstate.c then s.setPC (base+100) else s.setPC next
  | 7 => write .x6 368
  | 8 => load .x8 (r64 s .x0) 1312
  | 9 => write .x5 (r64 s .x8 + r64 s .x5 * r64 s .x6)
  | 10 => write .x3 (r64 s .x0 + r64 s .x5)
  | 11 => load .x6 (r64 s .x3) 0
  | 12 => write .x4 (Slot.high32 (r64 s .x4))
  | 13 => (s.setPState (OnStreamClose.ARM64.compare32 (r64 s .x6) (r64 s .x4))).setPC next
  | 14 => if !s.pstate.z then s.setPC (base+100) else s.setPC next
  | 15 => write .x6 (Slot.high32 (r64 s .x6))
  | 16 => if r64 s .x6 = 0 then s.setPC (base+100) else s.setPC next
  | 17 => load .x7 (r64 s .x3) 32
  | 18 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 3)).setPC next
  | 19 => if !s.pstate.z then s.setPC (base+100) else s.setPC next
  | 20 => load .x7 (r64 s .x3) 24
  | 21 => if (r64 s .x7).getLsbD 7 then s.setPC next else s.setPC (base+100)
  | 22 => store s.sp 16 .x5
  | 23 => write .x1 (s.sp+16)
  | 24 => (s.writeReg64 .lr next).setPC (base+464)
  | 25 => write .x0 0
  | 26 =>
    let restored := (s.writeReg64 .sp (address s.sp 32)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 27 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 28 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals first | rfl | exact BitVec.add_comm _ _ | bv_omega | cases (s.regs.read 7#5)[7] <;> rfl

end Libp2p.OnStreamReset.ARM64
