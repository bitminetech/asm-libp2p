import Proofs.OnStreamCloseARM64Steps
import Models.StreamNewARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.StreamNew.ARM64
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
  | 3 => s.spAligned = true ∧ write s.sp 32
  | 4 => read (r64 s .x1) 0 8
  | 6 => read (r64 s .x5) 1528 8
  | 10 => read (r64 s .x1) 1312 8
  | 11 => read (r64 s .x1) 1320 8
  | 13 => s.spAligned = true ∧ write s.sp 40 ∧ write s.sp 48
  | 15 => s.spAligned = true ∧ write s.sp 56
  | 16 => s.spAligned = true
  | 18 => s.spAligned = true ∧ read s.sp 32 8
  | 19 => read (r64 s .x2) 0 8
  | 21 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 23 => read (r64 s .x1) 0 8
  | 25 => read (r64 s .x0) 1296 8
  | 32 => write (r64 s .x6) 8
  | 33 => read (r64 s .x1) 8 8
  | 34 => write (r64 s .x6) 16
  | 35 => read (r64 s .x1) 16 8
  | 36 => write (r64 s .x6) 24
  | 37 => read (r64 s .x7) 16 8
  | 38 => write (r64 s .x6) 56
  | 40 => write (r64 s .x6) 64
  | 41 => write (r64 s .x6) 72
  | 43 => write (r64 s .x6) 88
  | 44 => write (r64 s .x6) 96
  | 45 => write (r64 s .x6) 120
  | 46 => read (r64 s .x7) 1520 8
  | 47 => write (r64 s .x6) 112
  | 48 => s.spAligned = true ∧ read s.sp 40 8
  | 55 => write (r64 s .x7) 1520
  | 56 => read (r64 s .x7) 1528 8
  | 58 => write (r64 s .x7) 1528
  | 64 => write (r64 s .x4) 120
  | 66 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 4 => load .x5 (r64 s .x1) 0
  | 5 => write .x5 (r64 s .x0 + r64 s .x5)
  | 6 => load .x5 (r64 s .x5) 1528
  | 7 => write .x5 (r64 s .x5 >>> 8)
  | 8 => write .x5 (r64 s .x5 - 1)
  | 9 => write .x1 (r64 s .x0)
  | 10 => load .x3 (r64 s .x1) 1312
  | 11 => load .x4 (r64 s .x1) 1320
  | 12 => write .x4 (r64 s .x4 &&& r64 s .x5)
  | 13 => (s.setMem ((s.mem.write64 (s.sp+40) (r64 s .x3)).write64 (s.sp+48) (r64 s .x4))).setPC next
  | 14 => write .x3 368
  | 15 => store s.sp 56 .x3
  | 16 => write .x0 (s.sp+40)
  | 17 => (s.writeReg64 .lr next).setPC (base-30784)
  | 18 => load .x2 s.sp 32
  | 19 => load .x3 (r64 s .x2) 0
  | 20 => if r64 s .x3 = 0 then s.setPC (base+260) else s.setPC next
  | 21 => ((s.writeReg64 .x0 (s.mem.read64 (s.sp+16))).writeReg64 .x1 (s.mem.read64 (s.sp+24))).setPC next
  | 22 => write .x6 (r64 s .x0 + r64 s .x3)
  | 23 => load .x4 (r64 s .x1) 0
  | 24 => write .x7 (r64 s .x0 + r64 s .x4)
  | 25 => load .x5 (r64 s .x0) 1296
  | 26 => write .x4 (r64 s .x4 - r64 s .x5)
  | 27 => write .x5 (0x1fb2)
  | 28 => write .x5 ((r64 s .x5 &&& ~~~(65535#64 <<< 16)) ||| (0xb1fb#64 <<< 16))
  | 29 => write .x5 ((r64 s .x5 &&& ~~~(65535#64 <<< 32)) ||| (0x1#64 <<< 32))
  | 30 => write .x4 (r64 s .x4 * r64 s .x5)
  | 31 => write .x4 ((r64 s .x4 >>> 5) &&& 0xffffffff#64)
  | 32 => store (r64 s .x6) 8 .x4
  | 33 => load .x4 (r64 s .x1) 8
  | 34 => store (r64 s .x6) 16 .x4
  | 35 => load .x4 (r64 s .x1) 16
  | 36 => store (r64 s .x6) 24 .x4
  | 37 => load .x4 (r64 s .x7) 16
  | 38 => store (r64 s .x6) 56 .x4
  | 39 => write .x4 (0x40000)
  | 40 => store (r64 s .x6) 64 .x4
  | 41 => store (r64 s .x6) 72 .x4
  | 42 => write .x4 (-0x1)
  | 43 => store (r64 s .x6) 88 .x4
  | 44 => store (r64 s .x6) 96 .x4
  | 45 => store (r64 s .x6) 120 .x4
  | 46 => load .x4 (r64 s .x7) 1520
  | 47 => store (r64 s .x6) 112 .x4
  | 48 => load .x5 s.sp 40
  | 49 => write .x3 (r64 s .x3 - r64 s .x5)
  | 50 => write .x6 (0x6f4e)
  | 51 => write .x6 ((r64 s .x6 &&& ~~~(65535#64 <<< 16)) ||| (0xd37a#64 <<< 16))
  | 52 => write .x6 ((r64 s .x6 &&& ~~~(65535#64 <<< 32)) ||| (0x1#64 <<< 32))
  | 53 => write .x3 (r64 s .x3 * r64 s .x6)
  | 54 => write .x3 ((r64 s .x3 >>> 5) &&& 0xffffffff#64)
  | 55 => store (r64 s .x7) 1520 .x3
  | 56 => load .x6 (r64 s .x7) 1528
  | 57 => write .x6 (r64 s .x6 + 0x1)
  | 58 => store (r64 s .x7) 1528 .x6
  | 59 => write .x6 (r64 s .x4 + 0x1)
  | 60 => if r64 s .x6 = 0 then s.setPC (base+260) else s.setPC next
  | 61 => write .x6 (0x170)
  | 62 => write .x4 (r64 s .x5 + r64 s .x4 * r64 s .x6)
  | 63 => write .x4 (r64 s .x0 + r64 s .x4)
  | 64 => store (r64 s .x4) 120 .x3
  | 65 => write .x0 0
  | 66 =>
    let restored := (s.writeReg64 .sp (address s.sp 80)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 67 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 68 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.StreamNew.ARM64
