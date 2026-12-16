import Proofs.OnStreamCloseARM64Steps
import Models.ConnNewARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ConnNew.ARM64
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
  | 1 | 10 | 22 | 23 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => s.spAligned = true ∧ write s.sp 32
  | 5 => read (r64 s .x1) 1296 8
  | 6 => read (r64 s .x1) 1304 8
  | 7 => s.spAligned = true ∧ write s.sp 40 ∧ write s.sp 48
  | 9 => s.spAligned = true ∧ write s.sp 56
  | 12 | 26 => s.spAligned = true ∧ read s.sp 32 8
  | 13 | 27 => read (r64 s .x2) 0 8
  | 15 | 25 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 16 => read (r64 s .x1) 0 8
  | 21 => s.spAligned = true ∧ write s.sp 64
  | 28 => s.spAligned = true ∧ read s.sp 72 8
  | 31 => read (r64 s .x3) 0 8
  | 33 => write (r64 s .x3) 0
  | 34 => write (r64 s .x2) 0
  | 37 => write (r64 s .x6) 128
  | 39 => s.spAligned = true ∧ read (r64 s .x1) 0 8 ∧ read (r64 s .x1) 8 8
  | 40 => write (r64 s .x3) 8
  | 42 => write (r64 s .x3) 16
  | 43 => write (r64 s .x3) 1520
  | 44 => write (r64 s .x3) 1464
  | 45 => write (r64 s .x3) 1544
  | 46 => read (r64 s .x0) 704 8
  | 48 => write (r64 s .x3) 64
  | 49 => read (r64 s .x0) 1584 8
  | 51 => write (r64 s .x0) 1584
  | 53 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let f := s.sp - 80
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => (s.setMem ((s.mem.write64 (s.sp+16) (r64 s .x0)).write64 (s.sp+24) (r64 s .x1))).setPC next
  | 3 => store s.sp 32 .x2
  | 4 => write .x1 (r64 s .x0)
  | 5 => load .x3 (r64 s .x1) 1296
  | 6 => load .x4 (r64 s .x1) 1304
  | 7 => (s.setMem ((s.mem.write64 (s.sp+40) (r64 s .x3)).write64 (s.sp+48) (r64 s .x4))).setPC next
  | 8 => write .x3 1680
  | 9 => store s.sp 56 .x3
  | 10 => write .x0 (s.sp+40)
  | 11 => (s.writeReg64 .lr next).setPC (base-95472)
  | 12 | 26 => load .x2 s.sp 32
  | 13 | 27 => load .x3 (r64 s .x2) 0
  | 14 => if r64 s .x3 = 0 then s.setPC (base+208) else s.setPC next
  | 15 | 25 => ((s.writeReg64 .x0 (s.mem.read64 (s.sp+16))).writeReg64 .x1 (s.mem.read64 (s.sp+24))).setPC next
  | 16 => load .x4 (r64 s .x1) 0
  | 17 => (s.setPState (logic (r64 s .x4 &&& 1024))).setPC next
  | 18 => if !s.pstate.z then s.setPC (base+152) else s.setPC next
  | 19 => write .x4 65536
  | 20 => write .x4 (r64 s .x4 + 16)
  | 21 => store s.sp 64 .x4
  | 22 => write .x1 (s.sp+64)
  | 23 => write .x2 (s.sp+72)
  | 24 => (s.writeReg64 .lr next).setPC (base-256)
  | 28 => load .x5 s.sp 72
  | 29 => if r64 s .x5 ≠ 0 then s.setPC (base+144) else s.setPC next
  | 30 | 38 => write .x3 (r64 s .x0 + r64 s .x3)
  | 31 => load .x4 (r64 s .x3) 0
  | 32 => write .x4 (r64 s .x4 &&& 0xffffffff)
  | 33 => store (r64 s .x3) 0 .x4
  | 34 => store (r64 s .x2) 0 .xzr
  | 35 => s.setPC (base+208)
  | 36 => write .x6 (r64 s .x0 + r64 s .x3)
  | 37 => store (r64 s .x6) 128 .x5
  | 39 => ((s.writeReg64 .x4 (s.mem.read64 (r64 s .x1))).writeReg64 .x5 (s.mem.read64 (r64 s .x1+8))).setPC next
  | 40 => store (r64 s .x3) 8 .x4
  | 41 => write .x4 (-1)
  | 42 => store (r64 s .x3) 16 .x4
  | 43 => store (r64 s .x3) 1520 .x4
  | 44 => store (r64 s .x3) 1464 .x4
  | 45 => store (r64 s .x3) 1544 .x4
  | 46 => load .x6 (r64 s .x0) 704
  | 47 => write .x5 (r64 s .x5 + r64 s .x6)
  | 48 => store (r64 s .x3) 64 .x5
  | 49 => load .x4 (r64 s .x0) 1584
  | 50 => write .x4 (r64 s .x4 + 1)
  | 51 => store (r64 s .x0) 1584 .x4
  | 52 => write .x0 0
  | 53 =>
    let restored := (s.writeReg64 .sp (address s.sp 80)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 54 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 55 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals first | (intro; decide) | rfl | exact BitVec.add_comm _ _ | bv_omega | cases (s.regs.read 4#5)[7] <;> rfl | cases (s.regs.read 4#5)[0] <;> rfl | cases (s.regs.read 4#5)[6] <;> rfl

end Libp2p.ConnNew.ARM64
