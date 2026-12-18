import Proofs.OnStreamCloseARM64Steps
import Models.GossipPeerUpARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.GossipPeerUp.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp-112) 0 ∧ write (s.sp-112) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => read (r64 s .x1) 0 8
  | 7 => read (r64 s .x0) 1328 8
  | 9 => s.spAligned = true ∧ write s.sp 32
  | 12 => write (r64 s .x4) 168
  | 13 => write (r64 s .x4) 176
  | 16 => s.spAligned = true ∧ read s.sp 16 8
  | 17 => read (r64 s .x1) 1176 8
  | 20 => s.spAligned = true ∧ write s.sp 56
  | 22 => s.spAligned = true ∧ write s.sp 64
  | 23 => s.spAligned = true ∧ write s.sp 72
  | 24 => s.spAligned = true ∧ read s.sp 48 8
  | 28 => s.spAligned = true ∧ read s.sp 16 8
  | 29 => s.spAligned = true ∧ read s.sp 32 8
  | 31 => read (r64 s .x4) 8 8
  | 34 => read (r64 s .x0) 1296 8
  | 36 => s.spAligned = true ∧ write s.sp 48
  | 38 => s.spAligned = true ∧ write s.sp 56
  | 40 => s.spAligned = true ∧ write s.sp 64
  | 41 => s.spAligned = true ∧ write s.sp 72
  | 42 => read (r64 s .x0) 1160 8
  | 43 => read (r64 s .x0) 1208 8
  | 47 => s.spAligned = true ∧ write s.sp 80
  | 51 => s.spAligned = true ∧ read s.sp 88 8
  | 53 => s.spAligned = true ∧ read s.sp 16 8
  | 57 => s.spAligned = true ∧ read s.sp 16 8
  | 58 => s.spAligned = true ∧ read s.sp 32 8
  | 60 => s.spAligned = true ∧ read s.sp 96 8
  | 61 => write (r64 s .x4) 80
  | 63 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let f := s.sp - 112
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x1
  | 4 => load .x5 (r64 s .x1) 0
  | 5 => write .x6 (0xb8)
  | 6 => write .x5 (r64 s .x5 * r64 s .x6)
  | 7 => load .x4 (r64 s .x0) 1328
  | 8 => write .x4 (r64 s .x4 + r64 s .x5)
  | 9 => store s.sp 32 .x4
  | 10 => write .x4 (r64 s .x4 + r64 s .x0)
  | 11 => write .x3 (0x0)
  | 12 => store (r64 s .x4) 168 .x3
  | 13 => store (r64 s .x4) 176 .x3
  | 14 => write .x2 (s.sp + 0x30)
  | 15 => (s.writeReg64 .lr next).setPC (base-3840)
  | 16 => load .x1 s.sp 16
  | 17 => load .x5 (r64 s .x1) 1176
  | 18 => write .x6 (0x30)
  | 19 => write .x5 (r64 s .x5 * r64 s .x6)
  | 20 => store s.sp 56 .x5
  | 21 => write .x3 (0x0)
  | 22 => store s.sp 64 .x3
  | 23 => store s.sp 72 .x5
  | 24 => load .x4 s.sp 48
  | 25 => write .x1 (r64 s .x1 + r64 s .x4)
  | 26 => write .x0 (s.sp + 0x38)
  | 27 => (s.writeReg64 .lr next).setPC (base-55696)
  | 28 => load .x0 s.sp 16
  | 29 => load .x4 s.sp 32
  | 30 => write .x4 (r64 s .x4 + r64 s .x0)
  | 31 => load .x5 (r64 s .x4) 8
  | 32 => write .x6 (0x690)
  | 33 => write .x5 (r64 s .x5 * r64 s .x6)
  | 34 => load .x4 (r64 s .x0) 1296
  | 35 => write .x4 (r64 s .x4 + r64 s .x5)
  | 36 => store s.sp 48 .x4
  | 37 => write .x3 (0x2)
  | 38 => store s.sp 56 .x3
  | 39 => write .x3 (0x0)
  | 40 => store s.sp 64 .x3
  | 41 => store s.sp 72 .x3
  | 42 => load .x4 (r64 s .x0) 1160
  | 43 => load .x5 (r64 s .x0) 1208
  | 44 => write .x4 (r64 s .x4 + r64 s .x5)
  | 45 => write .x3 (0x1)
  | 46 => write .x4 (r64 s .x4 + r64 s .x3)
  | 47 => store s.sp 80 .x4
  | 48 => write .x1 (s.sp + 0x30)
  | 49 => write .x2 (s.sp + 0x58)
  | 50 => (s.writeReg64 .lr next).setPC (base+49568)
  | 51 => load .x3 s.sp 88
  | 52 => if r64 s .x3 = 0 then s.setPC (base+248) else s.setPC next
  | 53 => load .x0 s.sp 16
  | 54 => write .x1 (s.sp + 0x58)
  | 55 => write .x2 (s.sp + 0x60)
  | 56 => (s.writeReg64 .lr next).setPC (base-22880)
  | 57 => load .x0 s.sp 16
  | 58 => load .x4 s.sp 32
  | 59 => write .x4 (r64 s .x4 + r64 s .x0)
  | 60 => load .x3 s.sp 96
  | 61 => store (r64 s .x4) 80 .x3
  | 62 => write .x0 (0x0)
  | 63 =>
    let restored := (s.writeReg64 .sp (address s.sp 112)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 64 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (Nat.mul 4 (Fin.val i))) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 65 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals intro; decide

end Libp2p.GossipPeerUp.ARM64
