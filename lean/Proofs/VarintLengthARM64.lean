import Models.VarintLengthARM64

namespace Libp2p.VarintLength.ARM64

open Arm64

theorem load_effect (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s =
      (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x0 + 0) 8 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg]

/-- Carry of the pinned model's subtract-with-flags comparison. -/
def compareFlags (a b : BitVec 64) : PState := (AddWithCarry64 a (~~~b) true).2

theorem compare_carry (a b : BitVec 64) :
    (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem compare_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s =
      (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := by
  rfl

theorem branch_effect (base : BitVec 64) (s : State) (value : BitVec 64)
    (flags : s.pstate = compareFlags value 128) :
    (program base).evalInst (.bCond .CC 16) s =
      (if value.toNat < 128 then s.setPC (s.pc + 16) else s.advancePC) := by
  change (if !s.pstate.c then s.setPC (s.pc + 16) else s.advancePC) = _
  rw [flags, compare_carry]
  by_cases below : value.toNat < 128
  · simp [below, show ¬ 128 ≤ value.toNat by omega]
  · simp [below, show 128 ≤ value.toNat by omega]

theorem increment_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x3 .x3 1 false) s =
      (s.writeReg64 .x3 (s.readReg64 .x3 + 1)).advancePC := by
  change (s.writeReg64 .x3 (evalAddSub .W64 .ADD (s.readReg64 .x3) 1 none).1).advancePC = _
  have add_exact (a b : BitVec 64) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
    change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
  rw [add_exact]

theorem jump_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.b 0xfffffffffffffff0) s = s.setPC (s.pc + 0xfffffffffffffff0) := by
  rfl

theorem shift_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x2 .x2 7 63) s =
      (s.writeReg64 .x2 (s.readReg64 .x2 >>> 7)).advancePC := by
  rfl

theorem store_effect (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    (program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x3))).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x1 + 0) 8 then _ else _) = _
  simp [grant, Memory.writeSized]

theorem initialize_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0) s =
      (s.writeReg64 .x3 1).advancePC := by
  rfl

theorem zero_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s =
      (s.writeReg64 .x0 0).advancePC := by
  rfl

theorem return_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by
  rfl

end Libp2p.VarintLength.ARM64
