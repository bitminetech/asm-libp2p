import Proofs.OnStreamCloseARM64Steps
import Models.SeenAddARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.SeenAdd.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp-48) 0 ∧ write (s.sp-48) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => s.spAligned = true ∧ write s.sp 32
  | 5 => read (r64 s .x0) 1536 8
  | 6 => read (r64 s .x0) 1376 8
  | 10 => read (r64 s .x0) 1368 8
  | 12 => read (r64 s .x1) 0 8
  | 16 => s.spAligned = true ∧ read s.sp 16 8
  | 17 => s.spAligned = true ∧ read s.sp 24 8
  | 18 => read (r64 s .x1) 0 8
  | 22 => s.spAligned = true ∧ read s.sp 16 8
  | 23 => s.spAligned = true ∧ read s.sp 24 8
  | 24 => s.spAligned = true ∧ read s.sp 32 8
  | 25 => read (r64 s .x1) 24 8
  | 26 => write (r64 s .x2) 0
  | 27 => read (r64 s .x0) 1368 8
  | 31 => read (r64 s .x1) 56 8
  | 32 => write (r64 s .x4) 0
  | 33 => read (r64 s .x1) 64 8
  | 34 => write (r64 s .x4) 8
  | 35 => read (r64 s .x1) 72 8
  | 36 => write (r64 s .x4) 16
  | 37 => read (r64 s .x1) 80 8
  | 38 => write (r64 s .x4) 24
  | 39 => read (r64 s .x1) 88 8
  | 40 => write (r64 s .x4) 32
  | 41 => read (r64 s .x1) 96 8
  | 42 => write (r64 s .x4) 40
  | 43 => read (r64 s .x1) 104 8
  | 44 => write (r64 s .x4) 48
  | 45 => read (r64 s .x1) 112 8
  | 46 => write (r64 s .x4) 64
  | 47 => write (r64 s .x4) 56
  | 48 => write (r64 s .x4) 72
  | 49 => write (r64 s .x4) 80
  | 50 => write (r64 s .x4) 88
  | 51 => read (r64 s .x0) 1376 8
  | 56 => write (r64 s .x0) 1528
  | 57 => read (r64 s .x0) 1536 8
  | 59 => write (r64 s .x0) 1536
  | 61 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let f := s.sp - 48
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x1
  | 4 => store s.sp 32 .x2
  | 5 => load .x4 (r64 s .x0) 1536
  | 6 => load .x5 (r64 s .x0) 1376
  | 7 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) (r64 s .x5))).setPC next
  | 8 => if !s.pstate.c then s.setPC (base+64) else s.setPC next
  | 9 => write .x3 (r64 s .x0 + 0x600)
  | 10 => load .x2 (r64 s .x0) 1368
  | 11 => write .x2 (r64 s .x0 + r64 s .x2)
  | 12 => load .x4 (r64 s .x1) 0
  | 13 => write .x0 (r64 s .x0 + r64 s .x4)
  | 14 => write .x1 (r64 s .x1 + 0x20)
  | 15 => (s.writeReg64 .lr next).setPC (base+46144)
  | 16 => load .x0 s.sp 16
  | 17 => load .x1 s.sp 24
  | 18 => load .x4 (r64 s .x1) 0
  | 19 => write .x0 (r64 s .x0 + r64 s .x4)
  | 20 => write .x1 (r64 s .x1 + 0x8)
  | 21 => (s.writeReg64 .lr next).setPC (base-720)
  | 22 => load .x0 s.sp 16
  | 23 => load .x1 s.sp 24
  | 24 => load .x2 s.sp 32
  | 25 => load .x3 (r64 s .x1) 24
  | 26 => store (r64 s .x2) 0 .x3
  | 27 => load .x4 (r64 s .x0) 1368
  | 28 => write .x5 (0x60)
  | 29 => write .x4 (r64 s .x4 + r64 s .x3 * r64 s .x5)
  | 30 => write .x4 (r64 s .x0 + r64 s .x4)
  | 31 => load .x5 (r64 s .x1) 56
  | 32 => store (r64 s .x4) 0 .x5
  | 33 => load .x5 (r64 s .x1) 64
  | 34 => store (r64 s .x4) 8 .x5
  | 35 => load .x5 (r64 s .x1) 72
  | 36 => store (r64 s .x4) 16 .x5
  | 37 => load .x5 (r64 s .x1) 80
  | 38 => store (r64 s .x4) 24 .x5
  | 39 => load .x5 (r64 s .x1) 88
  | 40 => store (r64 s .x4) 32 .x5
  | 41 => load .x5 (r64 s .x1) 96
  | 42 => store (r64 s .x4) 40 .x5
  | 43 => load .x5 (r64 s .x1) 104
  | 44 => store (r64 s .x4) 48 .x5
  | 45 => load .x5 (r64 s .x1) 112
  | 46 => store (r64 s .x4) 64 .x5
  | 47 => store (r64 s .x4) 56 .xzr
  | 48 => store (r64 s .x4) 72 .xzr
  | 49 => store (r64 s .x4) 80 .xzr
  | 50 => store (r64 s .x4) 88 .xzr
  | 51 => load .x4 (r64 s .x0) 1376
  | 52 => write .x3 (r64 s .x3 + 0x1)
  | 53 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) (r64 s .x4))).setPC next
  | 54 => if !s.pstate.c then s.setPC (base+224) else s.setPC next
  | 55 => write .x3 (0x0)
  | 56 => store (r64 s .x0) 1528 .x3
  | 57 => load .x4 (r64 s .x0) 1536
  | 58 => write .x4 (r64 s .x4 + 0x1)
  | 59 => store (r64 s .x0) 1536 .x4
  | 60 => write .x0 (0x0)
  | 61 =>
    let restored := (s.writeReg64 .sp (address s.sp 48)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 62 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 63 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.SeenAdd.ARM64
