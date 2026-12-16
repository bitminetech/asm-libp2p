import Proofs.OnStreamCloseARM64Steps
import Models.OnStreamWriteARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.OnStreamWrite.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp-80) 0 ∧ write (s.sp-80) 8
  | 1 | 5 | 25 | 31 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => s.spAligned = true ∧ write s.sp 32
  | 7 => s.spAligned = true ∧ read s.sp 56 8
  | 9 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 11 => read (r64 s .x3) 24 8
  | 15 => read (r64 s .x1) 16 8
  | 16 => s.spAligned = true ∧ write s.sp 64
  | 17 => read (r64 s .x1) 24 8
  | 18 => read (r64 s .x3) 104 8
  | 20 => read (r64 s .x0) 720 8
  | 23 => s.spAligned = true ∧ write s.sp 40 ∧ write s.sp 48
  | 29 => s.spAligned = true ∧ write s.sp 72
  | 30 => s.spAligned = true ∧ read s.sp 16 8
  | 32 => s.spAligned = true ∧ read s.sp 32 8
  | 35 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  let f := s.sp - 80
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => (s.setMem ((s.mem.write64 (s.sp+16) (r64 s .x0)).write64 (s.sp+24) (r64 s .x1))).setPC next
  | 3 => store s.sp 32 .x2
  | 4 => write .x1 (r64 s .x1 + 16)
  | 5 => write .x2 (s.sp + 56)
  | 6 => (s.writeReg64 .lr next).setPC (base-80)
  | 7 => load .x3 s.sp 56
  | 8 => if r64 s .x3 = 0 then s.setPC (base+136) else s.setPC next
  | 9 => ((s.writeReg64 .x0 (s.mem.read64 (s.sp+16))).writeReg64 .x1 (s.mem.read64 (s.sp+24))).setPC next
  | 10 => write .x3 (r64 s .x0 + r64 s .x3)
  | 11 => load .x4 (r64 s .x3) 24
  | 12 => write .x5 40
  | 13 => (s.setPState (logic (r64 s .x4 &&& r64 s .x5))).setPC next
  | 14 => if !s.pstate.z then s.setPC (base+136) else s.setPC next
  | 15 => load .x4 (r64 s .x1) 16
  | 16 => store s.sp 64 .x4
  | 17 => load .x4 (r64 s .x1) 24
  | 18 => load .x5 (r64 s .x3) 104
  | 19 => write .x5 (r64 s .x5 + r64 s .x4)
  | 20 => load .x6 (r64 s .x0) 720
  | 21 => cmp (r64 s .x5) (r64 s .x6)
  | 22 => if s.pstate.c && !s.pstate.z then s.setPC (base+112) else s.setPC next
  | 23 => (s.setMem ((s.mem.write64 (s.sp+40) 0).write64 (s.sp+48) (r64 s .x4))).setPC next
  | 24 => write .x2 (r64 s .x1 + 32)
  | 25 => write .x1 (s.sp+40)
  | 26 => (s.writeReg64 .lr next).setPC (base+64496)
  | 27 => if r64 s .x0 = 0 then s.setPC (base+136) else s.setPC next
  | 28 => write .x3 4
  | 29 => store s.sp 72 .x3
  | 30 => load .x0 s.sp 16
  | 31 => write .x1 (s.sp+56)
  | 32 => load .x2 s.sp 32
  | 33 => (s.writeReg64 .lr next).setPC (base-2208)
  | 34 => write .x0 0
  | 35 =>
    let restored := (s.writeReg64 .sp (address s.sp 80)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 36 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 37 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,logic,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc,grant]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals first | rfl | exact BitVec.add_comm _ _ | bv_omega | cases (s.regs.read 4#5)[7] <;> rfl | cases (s.regs.read 4#5)[0] <;> rfl | cases (s.regs.read 4#5)[6] <;> rfl

end Libp2p.OnStreamWrite.ARM64
