import Proofs.OnStreamCloseARM64Steps
import Models.StreamAbortARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.StreamAbort.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp-16) 0 ∧ write (s.sp-16) 8
  | 1 => s.spAligned = true
  | 2 => read (r64 s .x1) 0 8
  | 4 => read (r64 s .x3) 24 8
  | 5 => read (r64 s .x3) 32 8
  | 6 => read (r64 s .x2) 0 8
  | 7 => read (r64 s .x2) 8 8
  | 8 => read (r64 s .x2) 16 8
  | 17 => read (r64 s .x1) 8 8
  | 23 => read (r64 s .x3) 352 8
  | 28 => read (r64 s .x3) 48 8
  | 29 => read (r64 s .x1) 16 8
  | 30 => write (r64 s .x7) 24
  | 34 => write (r64 s .x2) 16
  | 35 => write (r64 s .x7) 0
  | 36 => write (r64 s .x7) 8
  | 37 => write (r64 s .x7) 16
  | 39 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  let f := s.sp - 16
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => load .x3 (r64 s .x1) 0
  | 3 => write .x3 (r64 s .x0 + r64 s .x3)
  | 4 => load .x4 (r64 s .x3) 24
  | 5 => load .x5 (r64 s .x3) 32
  | 6 => load .x6 (r64 s .x2) 0
  | 7 => load .x7 (r64 s .x2) 8
  | 8 => load .x8 (r64 s .x2) 16
  | 9 => write .x7 (r64 s .x7 + r64 s .x8)
  | 10 => write .x6 (r64 s .x6 - r64 s .x7)
  | 11 => write .x7 (r64 s .x2 + r64 s .x7)
  | 12 | 24 => cmp (r64 s .x5) 3
  | 13 => if !s.pstate.z then s.setPC (base+84) else s.setPC next
  | 14 => if (r64 s .x4).getLsbD 7 then s.setPC next else s.setPC (base+152)
  | 15 => cmp (r64 s .x6) 24
  | 16 | 27 => if !s.pstate.c then s.setPC (base+152) else s.setPC next
  | 17 => load .x9 (r64 s .x1) 8
  | 18 => write .x10 24
  | 19 => write .x11 15
  | 20 => s.setPC (base+132)
  | 21 => if r64 s .x5 = 0 then s.setPC next else s.setPC (base+152)
  | 22 => if (r64 s .x4).getLsbD 0 then s.setPC next else s.setPC (base+152)
  | 23 => load .x5 (r64 s .x3) 352
  | 25 => if !s.pstate.z then s.setPC (base+152) else s.setPC next
  | 26 => cmp (r64 s .x6) 32
  | 28 => load .x9 (r64 s .x3) 48
  | 29 => load .x12 (r64 s .x1) 16
  | 30 => store (r64 s .x7) 24 .x12
  | 31 => write .x10 32
  | 32 => write .x11 12
  | 33 => write .x8 (r64 s .x8 + r64 s .x10)
  | 34 => store (r64 s .x2) 16 .x8
  | 35 => store (r64 s .x7) 0 .x10
  | 36 => store (r64 s .x7) 8 .x11
  | 37 => store (r64 s .x7) 16 .x9
  | 38 => (s.writeReg64 .lr next).setPC (base+176)
  | 39 =>
    let restored := (s.writeReg64 .sp (address s.sp 16)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 40 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 41 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals first | rfl | exact BitVec.add_comm _ _ | bv_omega | cases (s.regs.read 4#5)[7] <;> rfl | cases (s.regs.read 4#5)[0] <;> rfl | cases (s.regs.read 4#5)[6] <;> rfl

end Libp2p.StreamAbort.ARM64
