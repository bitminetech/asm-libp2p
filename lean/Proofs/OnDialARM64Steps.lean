import Proofs.OnStreamCloseARM64Steps
import Models.OnDialARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.OnDial.ARM64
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
  | 4 => read (r64 s .x3) 0 8
  | 5 => read (r64 s .x1) 112 8
  | 8 => s.spAligned = true ∧ write s.sp 40 ∧ write s.sp 48
  | 9 => s.spAligned = true
  | 10 => s.spAligned = true
  | 12 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 13 => s.spAligned = true ∧ read s.sp 32 8
  | 14 => s.spAligned = true ∧ read s.sp 56 8
  | 15 => read (r64 s .x2) 16 8
  | 17 => read (r64 s .x2) 0 8
  | 20 => read (r64 s .x1) 16 8
  | 26 => s.spAligned = true ∧ write (r64 s .x5) 0 ∧ write (r64 s .x5) 8
  | 28 => s.spAligned = true ∧ write (r64 s .x5) 16 ∧ write (r64 s .x5) 24
  | 30 => write (r64 s .x2) 16
  | 33 => write (r64 s .x8) 24
  | 34 => s.spAligned = true ∧ read (r64 s .x1) 24 8 ∧ read (r64 s .x1) 32 8
  | 35 => s.spAligned = true ∧ write (r64 s .x8) 32 ∧ write (r64 s .x8) 40
  | 36 => s.spAligned = true ∧ read (r64 s .x1) 40 8 ∧ read (r64 s .x1) 48 8
  | 37 => s.spAligned = true ∧ write (r64 s .x8) 48 ∧ write (r64 s .x8) 56
  | 38 => read (r64 s .x1) 56 8
  | 39 => write (r64 s .x8) 72
  | 44 => s.mem.canRead (r64 s .x10 + r64 s .x9) 1 = true
  | 45 => s.mem.canWrite (r64 s .x11 + r64 s .x9) 1 = true
  | 47 => read (r64 s .x1) 112 8
  | 50 => write (r64 s .x8) 8
  | 51 => read (r64 s .x1) 120 8
  | 52 => write (r64 s .x8) 1672
  | 54 => read (r64 s .x8) 0 8
  | 57 => read (r64 s .x0) 1296 8
  | 67 => s.spAligned = true ∧ write (r64 s .x5) 0 ∧ write (r64 s .x5) 8
  | 68 => write (r64 s .x5) 16
  | 69 => s.spAligned = true ∧ read (r64 s .x1) 24 8 ∧ read (r64 s .x1) 32 8
  | 70 => s.spAligned = true ∧ write (r64 s .x5) 24 ∧ write (r64 s .x5) 32
  | 71 => s.spAligned = true ∧ read (r64 s .x1) 40 8 ∧ read (r64 s .x1) 48 8
  | 72 => s.spAligned = true ∧ write (r64 s .x5) 40 ∧ write (r64 s .x5) 48
  | 74 => write (r64 s .x2) 16
  | 76 => s.spAligned = true
  | 79 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 4 => load .x4 (r64 s .x3) 0
  | 5 => load .x5 (r64 s .x1) 112
  | 6 => write .x6 (0x1)
  | 7 => write .x5 (r64 s .x6 + (r64 s .x5 <<< 10))
  | 8 => (s.setMem ((s.mem.write64 (address s.sp 40) (r64 s .x5)).write64 (address s.sp 48) (r64 s .x4))).setPC next
  | 9 => write .x1 (s.sp+40)
  | 10 => write .x2 (s.sp+56)
  | 11 => (s.writeReg64 .lr next).setPC (base+70608)
  | 12 => ((s.writeReg64 .x0 (s.mem.read64 (address s.sp 16))).writeReg64 .x1 (s.mem.read64 (address s.sp 24))).setPC next
  | 13 => load .x2 s.sp 32
  | 14 => load .x3 s.sp 56
  | 15 => load .x4 (r64 s .x2) 16
  | 16 => write .x5 (r64 s .x4 + 0x18)
  | 17 => load .x6 (r64 s .x2) 0
  | 18 => write .x6 (r64 s .x6 - r64 s .x5)
  | 19 => write .x5 (r64 s .x2 + r64 s .x5)
  | 20 => load .x7 (r64 s .x1) 16
  | 21 => if r64 s .x3 = 0 then s.setPC next else s.setPC (base+128)
  | 22 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 32)).setPC next
  | 23 => if !s.pstate.c then s.setPC (base+312) else s.setPC next
  | 24 => write .x8 (0x20)
  | 25 => write .x9 (0x9)
  | 26 => (s.setMem ((s.mem.write64 (address (r64 s .x5) 0) (r64 s .x8)).write64 (address (r64 s .x5) 8) (r64 s .x9))).setPC next
  | 27 => write .x10 (0x4)
  | 28 => (s.setMem ((s.mem.write64 (address (r64 s .x5) 16) (r64 s .x7)).write64 (address (r64 s .x5) 24) (r64 s .x10))).setPC next
  | 29 => write .x4 (r64 s .x4 + 0x20)
  | 30 => store (r64 s .x2) 16 .x4
  | 31 => s.setPC (base+312)
  | 32 => write .x8 (r64 s .x0 + r64 s .x3)
  | 33 => store (r64 s .x8) 24 .x7
  | 34 => ((s.writeReg64 .x9 (s.mem.read64 (address (r64 s .x1) 24))).writeReg64 .x10 (s.mem.read64 (address (r64 s .x1) 32))).setPC next
  | 35 => (s.setMem ((s.mem.write64 (address (r64 s .x8) 32) (r64 s .x9)).write64 (address (r64 s .x8) 40) (r64 s .x10))).setPC next
  | 36 => ((s.writeReg64 .x9 (s.mem.read64 (address (r64 s .x1) 40))).writeReg64 .x10 (s.mem.read64 (address (r64 s .x1) 48))).setPC next
  | 37 => (s.setMem ((s.mem.write64 (address (r64 s .x8) 48) (r64 s .x9)).write64 (address (r64 s .x8) 56) (r64 s .x10))).setPC next
  | 38 => load .x9 (r64 s .x1) 56
  | 39 => store (r64 s .x8) 72 .x9
  | 40 => write .x10 (r64 s .x1 + 0x40)
  | 41 => write .x11 (r64 s .x8 + 0x50)
  | 42 => if r64 s .x9 = 0 then s.setPC (base+188) else s.setPC next
  | 43 => write .x9 (r64 s .x9 - 0x1)
  | 44 => write .x12 ((s.mem.read8 (r64 s .x10 + r64 s .x9)).zeroExtend 64)
  | 45 => (s.setMem (s.mem.write8 (r64 s .x11 + r64 s .x9) ((r64 s .x12).truncate 8))).setPC next
  | 46 => s.setPC (base+168)
  | 47 => load .x9 (r64 s .x1) 112
  | 48 => if r64 s .x9 = 0 then s.setPC (base+216) else s.setPC next
  | 49 => write .x10 (0xc01)
  | 50 => store (r64 s .x8) 8 .x10
  | 51 => load .x10 (r64 s .x1) 120
  | 52 => store (r64 s .x8) 1672 .x10
  | 53 => s.setPC (base+312)
  | 54 => load .x9 (r64 s .x8) 0
  | 55 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 56)).setPC next
  | 56 => if !s.pstate.c then s.setPC (base+304) else s.setPC next
  | 57 => load .x10 (r64 s .x0) 1296
  | 58 => write .x3 (r64 s .x3 - r64 s .x10)
  | 59 => write .x10 (0x1fb2)
  | 60 => write .x10 ((r64 s .x10 &&& ~~~(65535#64 <<< 16)) ||| (0xb1fb#64 <<< 16))
  | 61 => write .x10 ((r64 s .x10 &&& ~~~(65535#64 <<< 32)) ||| (0x1#64 <<< 32))
  | 62 => write .x3 (r64 s .x3 * r64 s .x10)
  | 63 => write .x3 ((r64 s .x3 >>> 5) &&& 0xffffffff#64)
  | 64 => write .x3 (r64 s .x3 ||| (r64 s .x9 <<< 32))
  | 65 => write .x8 (0x38)
  | 66 => write .x9 (0x1)
  | 67 => (s.setMem ((s.mem.write64 (address (r64 s .x5) 0) (r64 s .x8)).write64 (address (r64 s .x5) 8) (r64 s .x9))).setPC next
  | 68 => store (r64 s .x5) 16 .x3
  | 69 => ((s.writeReg64 .x9 (s.mem.read64 (address (r64 s .x1) 24))).writeReg64 .x10 (s.mem.read64 (address (r64 s .x1) 32))).setPC next
  | 70 => (s.setMem ((s.mem.write64 (address (r64 s .x5) 24) (r64 s .x9)).write64 (address (r64 s .x5) 32) (r64 s .x10))).setPC next
  | 71 => ((s.writeReg64 .x9 (s.mem.read64 (address (r64 s .x1) 40))).writeReg64 .x10 (s.mem.read64 (address (r64 s .x1) 48))).setPC next
  | 72 => (s.setMem ((s.mem.write64 (address (r64 s .x5) 40) (r64 s .x9)).write64 (address (r64 s .x5) 48) (r64 s .x10))).setPC next
  | 73 => write .x4 (r64 s .x4 + 0x38)
  | 74 => store (r64 s .x2) 16 .x4
  | 75 => s.setPC (base+312)
  | 76 => write .x1 (s.sp+56)
  | 77 => (s.writeReg64 .lr next).setPC (base-1024)
  | 78 => write .x0 (0x0)
  | 79 =>
    let restored := (s.writeReg64 .sp (address s.sp 80)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 80 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 81 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.OnDial.ARM64
