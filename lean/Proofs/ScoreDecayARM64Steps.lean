import Proofs.OnStreamCloseARM64Steps
import Models.ScoreDecayARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.ScoreDecay.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp-16) 0 ∧ write (s.sp-16) 8
  | 1 => s.spAligned = true
  | 3 => read (r64 s .x3) 1328 8
  | 5 => read (r64 s .x3) 1336 8
  | 6 => read (r64 s .x3) 1360 8
  | 9 => read (r64 s .x4) 0 8
  | 12 => read (r64 s .x3) 1344 8
  | 14 => read (r64 s .x3) 1352 8
  | 16 => read (r64 s .x6) 0 8
  | 18 => read (r64 s .x6) 8 8
  | 21 => read (r64 s .x3) 920 8
  | 48 => read (r64 s .x3) 1352 8
  | 55 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let f := s.sp - 16
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => write .x3 (r64 s .x0)
  | 3 => load .x4 (r64 s .x3) 1328
  | 4 => write .x4 (r64 s .x3 + r64 s .x4)
  | 5 => load .x5 (r64 s .x3) 1336
  | 6 => load .x8 (r64 s .x3) 1360
  | 7 => write .x8 (r64 s .x3 + r64 s .x8)
  | 8 => if r64 s .x5 = 0 then s.setPC (base+216) else s.setPC next
  | 9 => load .x9 (r64 s .x4) 0
  | 10 => write .x9 (r64 s .x9 >>> 32)
  | 11 => if r64 s .x9 = 0 then s.setPC (base+192) else s.setPC next
  | 12 => load .x6 (r64 s .x3) 1344
  | 13 => write .x6 (r64 s .x3 + r64 s .x6)
  | 14 => load .x7 (r64 s .x3) 1352
  | 15 => if r64 s .x7 = 0 then s.setPC (base+172) else s.setPC next
  | 16 => load .x9 (r64 s .x6) 0
  | 17 => if r64 s .x9 = 0 then s.setPC (base+156) else s.setPC next
  | 18 => load .x9 (r64 s .x6) 8
  | 19 => write .x9 (r64 s .x9 &&& 0x2)
  | 20 => if r64 s .x9 = 0 then s.setPC (base+156) else s.setPC next
  | 21 => load .x9 (r64 s .x3) 920
  | 22 => if r64 s .x9 = 0 then s.setPC (base+156) else s.setPC next
  | 23 => write .x0 (r64 s .x8 + 0x18)
  | 24 => write .x1 (r64 s .x6 + 0x168)
  | 25 => write .x2 (r64 s .x3 + 0x3d0)
  | 26 => (s.writeReg64 .lr next).setPC (base-48)
  | 27 => write .x0 (r64 s .x8 + 0x20)
  | 28 => write .x1 (r64 s .x6 + 0x180)
  | 29 => write .x2 (r64 s .x3 + 0x3d0)
  | 30 => (s.writeReg64 .lr next).setPC (base-48)
  | 31 => write .x0 (r64 s .x8 + 0x28)
  | 32 => write .x1 (r64 s .x6 + 0x1b0)
  | 33 => write .x2 (r64 s .x3 + 0x3d0)
  | 34 => (s.writeReg64 .lr next).setPC (base-48)
  | 35 => write .x0 (r64 s .x8 + 0x30)
  | 36 => write .x1 (r64 s .x6 + 0x1c0)
  | 37 => write .x2 (r64 s .x3 + 0x3d0)
  | 38 => (s.writeReg64 .lr next).setPC (base-48)
  | 39 => write .x6 (r64 s .x6 + 0x1c8)
  | 40 => write .x8 (r64 s .x8 + 0x40)
  | 41 => write .x7 (r64 s .x7 - 0x1)
  | 42 => s.setPC (base+60)
  | 43 => write .x0 (r64 s .x4 + 0x80)
  | 44 => write .x1 (r64 s .x3 + 0x408)
  | 45 => write .x2 (r64 s .x3 + 0x3d0)
  | 46 => (s.writeReg64 .lr next).setPC (base-48)
  | 47 => s.setPC (base+204)
  | 48 => load .x9 (r64 s .x3) 1352
  | 49 => write .x9 (r64 s .x9 <<< 6)
  | 50 => write .x8 (r64 s .x8 + r64 s .x9)
  | 51 => write .x4 (r64 s .x4 + 0xb8)
  | 52 => write .x5 (r64 s .x5 - 0x1)
  | 53 => s.setPC (base+32)
  | 54 => write .x0 (0x0)
  | 55 =>
    let restored := (s.writeReg64 .sp (address s.sp 16)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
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

end Libp2p.ScoreDecay.ARM64
