import Proofs.OnStreamCloseARM64Steps
import Models.SeenDropTailARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.SeenDropTail.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  match i with
  | 0 => s.mem.canRead (r64 s .x3) 8 = true
  | 5 => s.mem.canWrite (r64 s .x3) 8 = true
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  match i with
  | 0 => (s.writeReg64 .x4 (s.mem.read64 (r64 s .x3))).setPC (base+4)
  | 1 => if r64 s .x4 = 0 then s.setPC (base+8) else s.setPC (base+16)
  | 2 => (s.writeReg64 .x0 0).setPC (base+12)
  | 3 => s.setPC (r64 s .lr)
  | 4 => (s.writeReg64 .x4 (r64 s .x4 - 1)).setPC (base+20)
  | 5 => (s.setMem (s.mem.write64 (r64 s .x3) (r64 s .x4))).setPC (base+24)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 6 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield, Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals try bv_omega
  all_goals simp [evalBitfield,decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]

end Libp2p.SeenDropTail.ARM64
