import Proofs.YamuxEmitARM64Effects

namespace Libp2p.YamuxEmit.ARM64
open Arm64
set_option maxRecDepth 100000
set_option maxHeartbeats 35000000
set_option linter.unusedSimpArgs false

theorem evalScalar192 (base : Word) (s : State) (i : Fin 208)
    (within : i.val = 192 ∨ i.val = 193 ∨ i.val = 194 ∨ i.val = 195 ∨ i.val = 196 ∨ i.val = 197 ∨ i.val = 198 ∨ i.val = 199 ∨ i.val = 200 ∨ i.val = 201 ∨ i.val = 202 ∨ i.val = 203 ∨ i.val = 204 ∨ i.val = 205 ∨ i.val = 206 ∨ i.val = 207)
    (pc : s.pc = address base (Nat.mul 4 (Fin.val i))) (grant : allowed s i.val) :
    (program base).evalInst instructions[i.val] s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 at within
  rcases within with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [scalar]
    simp only [instructions, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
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
  all_goals first | (intro; decide) | bv_omega


end Libp2p.YamuxEmit.ARM64
