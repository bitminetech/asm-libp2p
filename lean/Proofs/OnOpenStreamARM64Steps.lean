import Proofs.OnStreamCloseARM64Steps
import Models.OnOpenStreamARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.OnOpenStream.ARM64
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
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => s.spAligned = true ∧ write s.sp 32
  | 6 => s.spAligned = true ∧ write s.sp 40
  | 10 => s.spAligned = true ∧ read s.sp 72 8
  | 12 => s.spAligned = true ∧ read s.sp 16 8
  | 14 => read (r64 s .x4) 8 8
  | 17 => read (r64 s .x0) 1296 8
  | 19 => s.spAligned = true ∧ write s.sp 48
  | 21 => read (r64 s .x4) 0 8
  | 26 => s.spAligned = true ∧ write s.sp 40
  | 27 => s.spAligned = true ∧ read s.sp 24 8
  | 28 => read (r64 s .x1) 32 8
  | 29 => s.spAligned = true ∧ write s.sp 64
  | 32 => s.spAligned = true ∧ write s.sp 80
  | 36 => s.spAligned = true ∧ read s.sp 56 8
  | 38 => s.spAligned = true ∧ read s.sp 16 8
  | 40 => s.spAligned = true ∧ read s.sp 24 8
  | 42 => s.spAligned = true ∧ read s.sp 80 8
  | 43 => s.spAligned = true ∧ write s.sp 88
  | 44 => s.spAligned = true ∧ write s.sp 112
  | 46 => s.spAligned = true ∧ write s.sp 72
  | 47 => s.spAligned = true ∧ write s.sp 96
  | 48 => s.spAligned = true ∧ write s.sp 104
  | 51 => s.spAligned = true ∧ read s.sp 48 8
  | 52 => s.spAligned = true ∧ write s.sp 72
  | 54 => s.spAligned = true ∧ write s.sp 80
  | 55 => s.spAligned = true ∧ read s.sp 24 8
  | 56 => read (r64 s .x1) 24 8
  | 57 => s.spAligned = true ∧ write s.sp 88
  | 58 => s.spAligned = true ∧ read s.sp 56 8
  | 59 => s.spAligned = true ∧ write s.sp 96
  | 60 => s.spAligned = true ∧ read s.sp 64 8
  | 61 => s.spAligned = true ∧ write s.sp 104
  | 62 => s.spAligned = true ∧ read s.sp 16 8
  | 66 => s.spAligned = true ∧ read s.sp 112 8
  | 69 => s.spAligned = true ∧ write s.sp 72
  | 71 => s.spAligned = true ∧ write s.sp 80
  | 72 => s.spAligned = true ∧ read s.sp 32 8
  | 76 => s.spAligned = true ∧ read s.sp 32 8
  | 77 => read (r64 s .x4) 8 8
  | 78 => read (r64 s .x4) 16 8
  | 82 => s.spAligned = true ∧ read s.sp 24 8
  | 83 => read (r64 s .x1) 24 8
  | 84 => write (r64 s .x4) 16
  | 85 => s.spAligned = true ∧ read s.sp 40 8
  | 86 => write (r64 s .x4) 24
  | 88 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x1
  | 4 => store s.sp 32 .x2
  | 5 => write .x3 (0x6)
  | 6 => store s.sp 40 .x3
  | 7 => write .x1 (r64 s .x1 + 0x10)
  | 8 => write .x2 (s.sp + 0x48)
  | 9 => (s.writeReg64 .lr next).setPC (base-96016)
  | 10 => load .x4 s.sp 72
  | 11 => if r64 s .x4 = 0 then s.setPC (base+272) else s.setPC next
  | 12 => load .x0 s.sp 16
  | 13 => write .x4 (r64 s .x4 + r64 s .x0)
  | 14 => load .x5 (r64 s .x4) 8
  | 15 => write .x6 (0x690)
  | 16 => write .x5 (r64 s .x5 * r64 s .x6)
  | 17 => load .x4 (r64 s .x0) 1296
  | 18 => write .x4 (r64 s .x4 + r64 s .x5)
  | 19 => store s.sp 48 .x4
  | 20 => write .x4 (r64 s .x4 + r64 s .x0)
  | 21 => load .x5 (r64 s .x4) 0
  | 22 => write .x5 (r64 s .x5 >>> 32)
  | 23 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 6)).setPC next
  | 24 => if !s.pstate.z then s.setPC (base+272) else s.setPC next
  | 25 => write .x3 (0x4)
  | 26 => store s.sp 40 .x3
  | 27 => load .x1 s.sp 24
  | 28 => load .x5 (r64 s .x1) 32
  | 29 => store s.sp 64 .x5
  | 30 => write .x6 (0x88)
  | 31 => write .x5 (r64 s .x5 * r64 s .x6)
  | 32 => store s.sp 80 .x5
  | 33 => write .x1 (s.sp + 0x50)
  | 34 => write .x2 (s.sp + 0x38)
  | 35 => (s.writeReg64 .lr next).setPC (base-656)
  | 36 => load .x2 s.sp 56
  | 37 => if r64 s .x2 = 0 then s.setPC (base+272) else s.setPC next
  | 38 => load .x0 s.sp 16
  | 39 => write .x2 (r64 s .x2 + r64 s .x0)
  | 40 => load .x1 s.sp 24
  | 41 => write .x1 (r64 s .x1 + 0x28)
  | 42 => load .x5 s.sp 80
  | 43 => store s.sp 88 .x5
  | 44 => store s.sp 112 .x5
  | 45 => write .x3 (0x0)
  | 46 => store s.sp 72 .x3
  | 47 => store s.sp 96 .x3
  | 48 => store s.sp 104 .x3
  | 49 => write .x0 (s.sp + 0x48)
  | 50 => (s.writeReg64 .lr next).setPC (base-98288)
  | 51 => load .x4 s.sp 48
  | 52 => store s.sp 72 .x4
  | 53 => write .x3 (0x3)
  | 54 => store s.sp 80 .x3
  | 55 => load .x1 s.sp 24
  | 56 => load .x3 (r64 s .x1) 24
  | 57 => store s.sp 88 .x3
  | 58 => load .x4 s.sp 56
  | 59 => store s.sp 96 .x4
  | 60 => load .x4 s.sp 64
  | 61 => store s.sp 104 .x4
  | 62 => load .x0 s.sp 16
  | 63 => write .x1 (s.sp + 0x48)
  | 64 => write .x2 (s.sp + 0x70)
  | 65 => (s.writeReg64 .lr next).setPC (base+7168)
  | 66 => load .x3 s.sp 112
  | 67 => if r64 s .x3 ≠ 0 then s.setPC (base+348) else s.setPC next
  | 68 => write .x3 (0x20)
  | 69 => store s.sp 72 .x3
  | 70 => write .x3 (0xc)
  | 71 => store s.sp 80 .x3
  | 72 => load .x0 s.sp 32
  | 73 => write .x1 (s.sp + 0x48)
  | 74 => (s.writeReg64 .lr next).setPC (base-96512)
  | 75 => if r64 s .x0 ≠ 0 then s.setPC (base+348) else s.setPC next
  | 76 => load .x4 s.sp 32
  | 77 => load .x5 (r64 s .x4) 8
  | 78 => load .x6 (r64 s .x4) 16
  | 79 => write .x4 (r64 s .x4 + r64 s .x5)
  | 80 => write .x4 (r64 s .x4 + r64 s .x6)
  | 81 => write .x4 (r64 s .x4 - 0x20)
  | 82 => load .x1 s.sp 24
  | 83 => load .x3 (r64 s .x1) 24
  | 84 => store (r64 s .x4) 16 .x3
  | 85 => load .x3 s.sp 40
  | 86 => store (r64 s .x4) 24 .x3
  | 87 => write .x0 (0x0)
  | 88 =>
    let restored := (s.writeReg64 .sp (address s.sp 128)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 89 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (Nat.mul 4 (Fin.val i))) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 90 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.OnOpenStream.ARM64
