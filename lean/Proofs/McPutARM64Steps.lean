import Proofs.OnStreamCloseARM64Steps
import Models.McPutARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.McPut.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp-32) 0 ∧ write (s.sp-32) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => read (r64 s .x0) 1552 8
  | 5 => read (r64 s .x0) 1400 8
  | 10 => s.spAligned = true ∧ read s.sp 16 8
  | 11 => s.spAligned = true ∧ read s.sp 24 8
  | 12 => read (r64 s .x1) 0 8
  | 16 => s.spAligned = true ∧ read s.sp 16 8
  | 17 => s.spAligned = true ∧ read s.sp 24 8
  | 18 => read (r64 s .x1) 24 8
  | 19 => read (r64 s .x1) 64 8
  | 21 => read (r64 s .x1) 72 8
  | 22 => write (r64 s .x4) 0
  | 23 => read (r64 s .x1) 80 8
  | 24 => write (r64 s .x4) 8
  | 25 => read (r64 s .x1) 88 8
  | 26 => write (r64 s .x4) 16
  | 27 => read (r64 s .x1) 96 8
  | 28 => write (r64 s .x4) 24
  | 29 => read (r64 s .x1) 104 8
  | 30 => write (r64 s .x4) 32
  | 31 => read (r64 s .x1) 112 8
  | 32 => write (r64 s .x4) 40
  | 33 => read (r64 s .x1) 120 8
  | 34 => write (r64 s .x4) 48
  | 35 => read (r64 s .x1) 128 8
  | 36 => write (r64 s .x4) 56
  | 37 => read (r64 s .x1) 136 8
  | 38 => write (r64 s .x4) 64
  | 40 => write (r64 s .x4) 72
  | 41 => read (r64 s .x1) 56 8
  | 44 => write (r64 s .x4) 0
  | 48 => read (r64 s .x0) 1400 8
  | 53 => write (r64 s .x0) 1544
  | 54 => read (r64 s .x0) 1552 8
  | 56 => write (r64 s .x0) 1552
  | 58 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let f := s.sp - 32
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x1
  | 4 => load .x4 (r64 s .x0) 1552
  | 5 => load .x5 (r64 s .x0) 1400
  | 6 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) (r64 s .x5))).setPC next
  | 7 => if !s.pstate.c then s.setPC (base+40) else s.setPC next
  | 8 => write .x1 (r64 s .x1 + 0x20)
  | 9 => (s.writeReg64 .lr next).setPC (base-96)
  | 10 => load .x0 s.sp 16
  | 11 => load .x1 s.sp 24
  | 12 => load .x4 (r64 s .x1) 0
  | 13 => write .x0 (r64 s .x0 + r64 s .x4)
  | 14 => write .x1 (r64 s .x1 + 0x8)
  | 15 => (s.writeReg64 .lr next).setPC (base-1968)
  | 16 => load .x0 s.sp 16
  | 17 => load .x1 s.sp 24
  | 18 => load .x3 (r64 s .x1) 24
  | 19 => load .x4 (r64 s .x1) 64
  | 20 => write .x4 (r64 s .x0 + r64 s .x4)
  | 21 => load .x5 (r64 s .x1) 72
  | 22 => store (r64 s .x4) 0 .x5
  | 23 => load .x5 (r64 s .x1) 80
  | 24 => store (r64 s .x4) 8 .x5
  | 25 => load .x5 (r64 s .x1) 88
  | 26 => store (r64 s .x4) 16 .x5
  | 27 => load .x5 (r64 s .x1) 96
  | 28 => store (r64 s .x4) 24 .x5
  | 29 => load .x5 (r64 s .x1) 104
  | 30 => store (r64 s .x4) 32 .x5
  | 31 => load .x5 (r64 s .x1) 112
  | 32 => store (r64 s .x4) 40 .x5
  | 33 => load .x5 (r64 s .x1) 120
  | 34 => store (r64 s .x4) 48 .x5
  | 35 => load .x5 (r64 s .x1) 128
  | 36 => store (r64 s .x4) 56 .x5
  | 37 => load .x5 (r64 s .x1) 136
  | 38 => store (r64 s .x4) 64 .x5
  | 39 => write .x5 (0x1)
  | 40 => store (r64 s .x4) 72 .x5
  | 41 => load .x5 (r64 s .x1) 56
  | 42 => write .x5 (r64 s .x4 + r64 s .x5)
  | 43 => write .x4 (r64 s .x4 + 0x50)
  | 44 => store (r64 s .x4) 0 .xzr
  | 45 => write .x4 (r64 s .x4 + 0x8)
  | 46 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) (r64 s .x5))).setPC next
  | 47 => if !s.pstate.z then s.setPC (base+176) else s.setPC next
  | 48 => load .x4 (r64 s .x0) 1400
  | 49 => write .x3 (r64 s .x3 + 0x1)
  | 50 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) (r64 s .x4))).setPC next
  | 51 => if !s.pstate.c then s.setPC (base+212) else s.setPC next
  | 52 => write .x3 (0x0)
  | 53 => store (r64 s .x0) 1544 .x3
  | 54 => load .x4 (r64 s .x0) 1552
  | 55 => write .x4 (r64 s .x4 + 0x1)
  | 56 => store (r64 s .x0) 1552 .x4
  | 57 => write .x0 (0x0)
  | 58 =>
    let restored := (s.writeReg64 .sp (address s.sp 32)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 59 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 60 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,logic,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc,grant]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try rw [show BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 4294967295#64 by decide]
  all_goals try bv_omega

end Libp2p.McPut.ARM64
