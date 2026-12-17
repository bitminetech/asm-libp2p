import Proofs.OnStreamCloseARM64Steps
import Models.OnAcceptedARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.OnAccepted.ARM64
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
  | 5 => s.spAligned = true ∧ write s.sp 40 ∧ write s.sp 48
  | 6 => s.spAligned = true
  | 7 => s.spAligned = true
  | 9 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 10 => s.spAligned = true ∧ read s.sp 32 8
  | 11 => s.spAligned = true ∧ read s.sp 56 8
  | 12 => read (r64 s .x2) 16 8
  | 14 => read (r64 s .x2) 0 8
  | 17 => read (r64 s .x1) 16 8
  | 23 => s.spAligned = true ∧ write (r64 s .x5) 0 ∧ write (r64 s .x5) 8
  | 24 => write (r64 s .x5) 16
  | 26 => write (r64 s .x2) 16
  | 29 => s.spAligned = true ∧ read (r64 s .x1) 24 8 ∧ read (r64 s .x1) 32 8
  | 30 => s.spAligned = true ∧ write (r64 s .x8) 32 ∧ write (r64 s .x8) 40
  | 31 => s.spAligned = true ∧ read (r64 s .x1) 40 8 ∧ read (r64 s .x1) 48 8
  | 32 => s.spAligned = true ∧ write (r64 s .x8) 48 ∧ write (r64 s .x8) 56
  | 33 => read (r64 s .x8) 0 8
  | 36 => write (r64 s .x8) 0
  | 39 => read (r64 s .x0) 1296 8
  | 49 => s.spAligned = true ∧ write (r64 s .x5) 0 ∧ write (r64 s .x5) 8
  | 50 => s.spAligned = true ∧ write (r64 s .x5) 16 ∧ write (r64 s .x5) 24
  | 52 => write (r64 s .x2) 16
  | 54 => s.spAligned = true
  | 57 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 5 => (s.setMem ((s.mem.write64 (address s.sp 40) (r64 s .xzr)).write64 (address s.sp 48) (r64 s .x4))).setPC next
  | 6 => write .x1 (s.sp+40)
  | 7 => write .x2 (s.sp+56)
  | 8 => (s.writeReg64 .lr next).setPC (base+12368)
  | 9 => ((s.writeReg64 .x0 (s.mem.read64 (address s.sp 16))).writeReg64 .x1 (s.mem.read64 (address s.sp 24))).setPC next
  | 10 => load .x2 s.sp 32
  | 11 => load .x3 s.sp 56
  | 12 => load .x4 (r64 s .x2) 16
  | 13 => write .x5 (r64 s .x4 + 0x18)
  | 14 => load .x6 (r64 s .x2) 0
  | 15 => write .x6 (r64 s .x6 - r64 s .x5)
  | 16 => write .x5 (r64 s .x2 + r64 s .x5)
  | 17 => load .x7 (r64 s .x1) 16
  | 18 => if r64 s .x3 = 0 then s.setPC next else s.setPC (base+112)
  | 19 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 24)).setPC next
  | 20 => if !s.pstate.c then s.setPC (base+224) else s.setPC next
  | 21 => write .x8 (0x18)
  | 22 => write .x9 (0x3)
  | 23 => (s.setMem ((s.mem.write64 (address (r64 s .x5) 0) (r64 s .x8)).write64 (address (r64 s .x5) 8) (r64 s .x9))).setPC next
  | 24 => store (r64 s .x5) 16 .x7
  | 25 => write .x4 (r64 s .x4 + 0x18)
  | 26 => store (r64 s .x2) 16 .x4
  | 27 => s.setPC (base+224)
  | 28 => write .x8 (r64 s .x0 + r64 s .x3)
  | 29 => ((s.writeReg64 .x9 (s.mem.read64 (address (r64 s .x1) 24))).writeReg64 .x10 (s.mem.read64 (address (r64 s .x1) 32))).setPC next
  | 30 => (s.setMem ((s.mem.write64 (address (r64 s .x8) 32) (r64 s .x9)).write64 (address (r64 s .x8) 40) (r64 s .x10))).setPC next
  | 31 => ((s.writeReg64 .x9 (s.mem.read64 (address (r64 s .x1) 40))).writeReg64 .x10 (s.mem.read64 (address (r64 s .x1) 48))).setPC next
  | 32 => (s.setMem ((s.mem.write64 (address (r64 s .x8) 48) (r64 s .x9)).write64 (address (r64 s .x8) 56) (r64 s .x10))).setPC next
  | 33 => load .x9 (r64 s .x8) 0
  | 34 => write .x10 (0x2)
  | 35 => write .x10 (r64 s .x9 + (r64 s .x10 <<< 32))
  | 36 => store (r64 s .x8) 0 .x10
  | 37 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 32)).setPC next
  | 38 => if !s.pstate.c then s.setPC (base+216) else s.setPC next
  | 39 => load .x10 (r64 s .x0) 1296
  | 40 => write .x3 (r64 s .x3 - r64 s .x10)
  | 41 => write .x10 (0x1fb2)
  | 42 => write .x10 ((r64 s .x10 &&& ~~~(65535#64 <<< 16)) ||| (0xb1fb#64 <<< 16))
  | 43 => write .x10 ((r64 s .x10 &&& ~~~(65535#64 <<< 32)) ||| (0x1#64 <<< 32))
  | 44 => write .x3 (r64 s .x3 * r64 s .x10)
  | 45 => write .x3 ((r64 s .x3 >>> 5) &&& 0xffffffff#64)
  | 46 => write .x3 (r64 s .x3 ||| (r64 s .x9 <<< 32))
  | 47 => write .x8 (0x20)
  | 48 => write .x9 (0x2)
  | 49 => (s.setMem ((s.mem.write64 (address (r64 s .x5) 0) (r64 s .x8)).write64 (address (r64 s .x5) 8) (r64 s .x9))).setPC next
  | 50 => (s.setMem ((s.mem.write64 (address (r64 s .x5) 16) (r64 s .x7)).write64 (address (r64 s .x5) 24) (r64 s .x3))).setPC next
  | 51 => write .x4 (r64 s .x4 + 0x20)
  | 52 => store (r64 s .x2) 16 .x4
  | 53 => s.setPC (base+224)
  | 54 => write .x1 (s.sp+56)
  | 55 => (s.writeReg64 .lr next).setPC (base-59264)
  | 56 => write .x0 (0x0)
  | 57 =>
    let restored := (s.writeReg64 .sp (address s.sp 80)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 58 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 59 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.OnAccepted.ARM64
