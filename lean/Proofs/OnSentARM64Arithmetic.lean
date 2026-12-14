import Requirements.OnSentARM64
import Proofs.VarintLengthARM64

namespace Libp2p.OnSent.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags compare_carry)

set_option linter.unusedSimpArgs false

theorem add64 (a b : Word) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

private theorem addWithCarry_low (a b : Word) (carry : Bool) :
    (AddWithCarry64 a b carry).1 = a + b + (if carry then 1 else 0) := by
  cases carry
  · change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = a + b + 0
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
  · change (1#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = a + b + 1
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem sub64 (a b : Word) : (evalAddSub .W64 .SUB a b none).1 = a - b := by
  change (AddWithCarry64 a (~~~b) true).1 = _
  rw [addWithCarry_low]
  simp [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]

theorem eval_address (base : Word) (s : State) :
    (program base).evalInst instructions[9]! s =
      (s.writeReg64 .x8 (s.readReg64 .x0 + s.readReg64 .x8)).advancePC := by
  change (program base).evalInst (.addSubShift .W64 .ADD .x8 .x0 .x8 .LSL 0) s = _
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, State.readReg,
    State.writeReg, add64]
  have flag (a b : Word) : (evalAddSub .W64 .ADD a b none).2 = none := rfl
  rw [flag]
  simp [shift64]

theorem eval_compare (base : Word) (s : State) :
    (program base).evalInst instructions[12]! s =
      (s.setPState (compareFlags (s.readReg64 .x10) (s.readReg64 .x9))).advancePC := by
  change (program base).evalInst (.addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0) s = _
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, State.readReg,
    State.writeReg, State.writeReg64, compareFlags, evalAddSub, shift64]

theorem eval_select (base : Word) (s : State) :
    (program base).evalInst instructions[13]! s =
      (s.writeReg64 .x10 (if s.pstate.c then s.readReg64 .x9 else s.readReg64 .x10)).advancePC := by
  change (program base).evalInst (.condSelect .W64 .CSEL .x10 .x10 .x9 .CC) s = _
  cases h : s.pstate.c <;> simp [Program.evalInst, execInstWithSvc, execCondSelect,
    ConditionHolds, h, State.readReg, State.writeReg]

theorem eval_subtract (base : Word) (s : State) :
    (program base).evalInst instructions[14]! s =
      (s.writeReg64 .x9 (s.readReg64 .x9 - s.readReg64 .x10)).advancePC := by
  change (program base).evalInst (.addSubShift .W64 .SUB .x9 .x9 .x10 .LSL 0) s = _
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, State.readReg,
    State.writeReg, sub64]
  have flag (a b : Word) : (evalAddSub .W64 .SUB a b none).2 = none := rfl
  rw [flag]
  simp [shift64]

theorem clamp_select (old count : Word) :
    old - (if (compareFlags count old).c then old else count) = subtract old count := by
  rw [compare_carry, subtract_eq_clamp]
  by_cases lt : count.toNat < old.toNat
  · simp [lt, Nat.not_le_of_gt lt]
  · simp [lt, Nat.le_of_not_gt lt]

end Libp2p.OnSent.ARM64
