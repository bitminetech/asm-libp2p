import Proofs.OnStreamCloseARM64Steps
import Models.GSIDontWantARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.GSIDontWant.ARM64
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
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => read (r64 s .x0) 1168 8
  | 5 => read (r64 s .x1) 0 8
  | 8 => read (r64 s .x0) 1336 8
  | 9 => read (r64 s .x0) 1328 8
  | 10 => read (r64 s .x1) 16 8
  | 12 => read (r64 s .x1) 8 8
  | 16 => read (r64 s .x6) 0 8
  | 20 => read (r64 s .x6) 72 8
  | 25 => read (r64 s .x6) 80 8
  | 29 => read (r64 s .x6) 0 8
  | 35 => read (r64 s .x1) 32 8
  | 38 => s.spAligned = true ∧ write s.sp 32
  | 39 => s.spAligned = true ∧ write s.sp 40
  | 40 => s.spAligned = true ∧ write s.sp 48
  | 42 => write (r64 s .x1) 40
  | 44 => s.spAligned = true ∧ read s.sp 16 8
  | 45 => s.spAligned = true ∧ read s.sp 24 8
  | 46 => s.spAligned = true ∧ read s.sp 32 8
  | 47 => s.spAligned = true ∧ read s.sp 40 8
  | 48 => s.spAligned = true ∧ read s.sp 48 8
  | 49 => read (r64 s .x1) 24 8
  | 55 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 3 => load .x5 (r64 s .x0) 1168
  | 4 => if r64 s .x5 = 0 then s.setPC (base+216) else s.setPC next
  | 5 => load .x6 (r64 s .x1) 0
  | 6 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 7 => if !s.pstate.c then s.setPC (base+216) else s.setPC next
  | 8 => load .x2 (r64 s .x0) 1336
  | 9 => load .x3 (r64 s .x0) 1328
  | 10 => load .x4 (r64 s .x1) 16
  | 11 => if r64 s .x2 = 0 then s.setPC (base+216) else s.setPC next
  | 12 => load .x5 (r64 s .x1) 8
  | 13 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) (r64 s .x5))).setPC next
  | 14 => if s.pstate.z then s.setPC (base+196) else s.setPC next
  | 15 => write .x6 (r64 s .x0 + r64 s .x3)
  | 16 => load .x5 (r64 s .x6) 0
  | 17 => write .x5 (r64 s .x5 >>> 32)
  | 18 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 19 => if !s.pstate.z then s.setPC (base+196) else s.setPC next
  | 20 => load .x7 (r64 s .x6) 72
  | 21 => write .x8 (0xa)
  | 22 => write .x5 (r64 s .x7 &&& r64 s .x8)
  | 23 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 10)).setPC next
  | 24 => if !s.pstate.z then s.setPC (base+196) else s.setPC next
  | 25 => load .x5 (r64 s .x6) 80
  | 26 => write .x5 (r64 s .x5 + 0x1)
  | 27 => if r64 s .x5 = 0 then s.setPC (base+196) else s.setPC next
  | 28 => write .x6 (r64 s .x0 + r64 s .x4)
  | 29 => load .x6 (r64 s .x6) 0
  | 30 => write .x5 (r64 s .x6 &&& 0x3)
  | 31 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next
  | 32 => if !s.pstate.z then s.setPC (base+196) else s.setPC next
  | 33 => write .x7 (r64 s .x7 >>> 2)
  | 34 => write .x5 (r64 s .x6 &&& r64 s .x7)
  | 35 => load .x6 (r64 s .x1) 32
  | 36 => write .x5 (r64 s .x5 &&& r64 s .x6)
  | 37 => if r64 s .x5 ≠ 0 then s.setPC (base+196) else s.setPC next
  | 38 => store s.sp 32 .x2
  | 39 => store s.sp 40 .x3
  | 40 => store s.sp 48 .x4
  | 41 => write .x1 (r64 s .x1 + 0x30)
  | 42 => store (r64 s .x1) 40 .x3
  | 43 => (s.writeReg64 .lr next).setPC (base-65664)
  | 44 => load .x0 s.sp 16
  | 45 => load .x1 s.sp 24
  | 46 => load .x2 s.sp 32
  | 47 => load .x3 s.sp 40
  | 48 => load .x4 s.sp 48
  | 49 => load .x5 (r64 s .x1) 24
  | 50 => write .x4 (r64 s .x4 + r64 s .x5)
  | 51 => write .x3 (r64 s .x3 + 0xb8)
  | 52 => write .x2 (r64 s .x2 - 0x1)
  | 53 => s.setPC (base+44)
  | 54 => write .x0 (0x0)
  | 55 =>
    let restored := (s.writeReg64 .sp (address s.sp 80)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 56 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (Nat.mul 4 (Fin.val i))) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 57 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.GSIDontWant.ARM64
