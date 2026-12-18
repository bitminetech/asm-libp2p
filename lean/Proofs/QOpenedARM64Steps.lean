import Proofs.OnStreamCloseARM64Steps
import Models.QOpenedARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.QOpened.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp-128) 0 ∧ write (s.sp-128) 8
  | 1 => s.spAligned = true
  | 5 => s.spAligned = true ∧ write s.sp 16
  | 6 => s.spAligned = true ∧ write s.sp 24
  | 7 => s.spAligned = true ∧ write s.sp 32
  | 8 => read (r64 s .x1) 16 8
  | 9 => s.spAligned = true ∧ write s.sp 40
  | 10 => read (r64 s .x1) 32 8
  | 12 => s.spAligned = true ∧ write s.sp 56
  | 16 => s.spAligned = true ∧ read s.sp 48 8
  | 18 => s.spAligned = true ∧ read s.sp 16 8
  | 20 => read (r64 s .x4) 16 8
  | 22 => read (r64 s .x4) 8 8
  | 25 => read (r64 s .x0) 1296 8
  | 28 => read (r64 s .x4) 8 8
  | 31 => read (r64 s .x4) 1664 8
  | 32 => s.spAligned = true ∧ read s.sp 24 8
  | 33 => read (r64 s .x1) 24 8
  | 36 => s.spAligned = true ∧ read s.sp 40 8
  | 39 => s.spAligned = true ∧ write s.sp 64
  | 41 => s.spAligned = true ∧ read s.sp 32 8
  | 47 => s.spAligned = true ∧ read s.sp 72 8
  | 49 => s.spAligned = true ∧ read s.sp 16 8
  | 51 => read (r64 s .x4) 0 8
  | 55 => s.spAligned = true ∧ read s.sp 40 8
  | 57 => s.spAligned = true ∧ write s.sp 80
  | 59 => s.spAligned = true ∧ write s.sp 88
  | 63 => s.spAligned = true ∧ read s.sp 48 8
  | 66 => s.spAligned = true ∧ read s.sp 40 8
  | 68 => s.spAligned = true ∧ read s.sp 16 8
  | 69 => read (r64 s .x0) 1504 8
  | 74 => s.spAligned = true ∧ read s.sp 16 8
  | 78 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let f := s.sp - 128
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => write .x3 (r64 s .x0)
  | 3 => write .x0 (r64 s .x1)
  | 4 => write .x1 (r64 s .x3)
  | 5 => store s.sp 16 .x0
  | 6 => store s.sp 24 .x1
  | 7 => store s.sp 32 .x2
  | 8 => load .x4 (r64 s .x1) 16
  | 9 => store s.sp 40 .x4
  | 10 => load .x3 (r64 s .x1) 32
  | 11 => if r64 s .x3 = 0 then s.setPC (base+176) else s.setPC next
  | 12 => store s.sp 56 .x3
  | 13 => write .x1 (s.sp + 0x38)
  | 14 => write .x2 (s.sp + 0x30)
  | 15 => (s.writeReg64 .lr next).setPC (base-78000)
  | 16 => load .x4 s.sp 48
  | 17 => if r64 s .x4 = 0 then s.setPC (base+264) else s.setPC next
  | 18 => load .x0 s.sp 16
  | 19 => write .x4 (r64 s .x4 + r64 s .x0)
  | 20 => load .x3 (r64 s .x4) 16
  | 21 => if r64 s .x3 ≠ 0 then s.setPC (base+264) else s.setPC next
  | 22 => load .x5 (r64 s .x4) 8
  | 23 => write .x6 (0x690)
  | 24 => write .x5 (r64 s .x5 * r64 s .x6)
  | 25 => load .x4 (r64 s .x0) 1296
  | 26 => write .x4 (r64 s .x4 + r64 s .x5)
  | 27 => write .x4 (r64 s .x4 + r64 s .x0)
  | 28 => load .x5 (r64 s .x4) 8
  | 29 => write .x5 (r64 s .x5 &&& 0x400)
  | 30 => if r64 s .x5 = 0 then s.setPC (base+264) else s.setPC next
  | 31 => load .x5 (r64 s .x4) 1664
  | 32 => load .x1 s.sp 24
  | 33 => load .x6 (r64 s .x1) 24
  | 34 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x6))).setPC next
  | 35 => if !s.pstate.z then s.setPC (base+264) else s.setPC next
  | 36 => load .x4 s.sp 40
  | 37 => if r64 s .x4 ≠ 0 then s.setPC (base+296) else s.setPC next
  | 38 => write .x3 (0x4)
  | 39 => store s.sp 64 .x3
  | 40 => write .x1 (s.sp + 0x30)
  | 41 => load .x2 s.sp 32
  | 42 => (s.writeReg64 .lr next).setPC (base-44048)
  | 43 => s.setPC (base+308)
  | 44 => write .x1 (r64 s .x1 + 0x18)
  | 45 => write .x2 (s.sp + 0x48)
  | 46 => (s.writeReg64 .lr next).setPC (base-1856)
  | 47 => load .x4 s.sp 72
  | 48 => if r64 s .x4 = 0 then s.setPC (base+264) else s.setPC next
  | 49 => load .x0 s.sp 16
  | 50 => write .x4 (r64 s .x4 + r64 s .x0)
  | 51 => load .x5 (r64 s .x4) 0
  | 52 => write .x5 (r64 s .x5 >>> 32)
  | 53 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 6)).setPC next
  | 54 => if !s.pstate.z then s.setPC (base+264) else s.setPC next
  | 55 => load .x4 s.sp 40
  | 56 => if r64 s .x4 = 0 then s.setPC (base+308) else s.setPC next
  | 57 => store s.sp 80 .x4
  | 58 => write .x3 (0x0)
  | 59 => store s.sp 88 .x3
  | 60 => write .x1 (s.sp + 0x48)
  | 61 => write .x2 (s.sp + 0x30)
  | 62 => (s.writeReg64 .lr next).setPC (base-47008)
  | 63 => load .x4 s.sp 48
  | 64 => if r64 s .x4 = 0 then s.setPC (base+264) else s.setPC next
  | 65 => s.setPC (base+296)
  | 66 => load .x4 s.sp 40
  | 67 => if r64 s .x4 = 0 then s.setPC (base+308) else s.setPC next
  | 68 => load .x0 s.sp 16
  | 69 => load .x4 (r64 s .x0) 1504
  | 70 => write .x0 (r64 s .x0 + r64 s .x4)
  | 71 => write .x1 (s.sp + 0x28)
  | 72 => (s.writeReg64 .lr next).setPC (base-2176)
  | 73 => s.setPC (base+308)
  | 74 => load .x0 s.sp 16
  | 75 => write .x1 (s.sp + 0x28)
  | 76 => (s.writeReg64 .lr next).setPC (base-1568)
  | 77 => write .x0 (0x0)
  | 78 =>
    let restored := (s.writeReg64 .sp (address s.sp 128)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 79 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (Nat.mul 4 (Fin.val i))) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 80 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.QOpened.ARM64
