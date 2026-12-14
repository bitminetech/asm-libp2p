import Models.ShellLayoutARM64
import Proofs.VarintLengthARM64
import Proofs.ShellLayoutReference

namespace Libp2p.ShellLayout.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry StepsN)

@[simp] theorem load (base : BitVec 64) (s : State) (rd : Reg) (offset : BitVec 64)
    (grant : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false rd (.Offset .x0 offset)) s =
      (s.writeReg64 rd (s.mem.read64 (s.readReg64 .x0 + offset))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x0 + offset) 8 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg]

@[simp] theorem add_imm (base : BitVec 64) (s : State) (rd rn : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD rd rn imm false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm.setWidth 64)).advancePC := by
  change (s.writeReg64 rd (evalAddSub .W64 .ADD (s.readReg64 rn) (imm.setWidth 64) none).1).advancePC = _
  have add_exact (a b : BitVec 64) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
    change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
  rw [add_exact]

@[simp] theorem cmp (base : BitVec 64) (s : State) (rn rm : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 rn) (s.readReg64 rm))).advancePC := by
  change (s.setPState (compareFlags (s.readReg64 rn) (s.readReg64 rm <<< 0))).advancePC = _
  rw [BitVec.shiftLeft_zero]

theorem compare_zero (x y : BitVec 64) : (compareFlags x y).z = (x == y) := by
  change (((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 : BitVec 64) == 0) = (x == y)
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
  rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq]
  change (1#64 + (~~~y + x) == 0#64) = (x == y)
  have identity : 1#64 + (~~~y + x) = x - y := calc
    _ = x + (~~~y + 1#64) := by ac_rfl
    _ = x - y := by rw [← BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
  rw [identity]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

@[simp] theorem branch_hi (base : BitVec 64) (s : State) (x y d : BitVec 64)
    (flags : s.pstate = compareFlags x y) :
    (program base).evalInst (.bCond .HI d) s =
      (if y.toNat < x.toNat then s.setPC (s.pc + d) else s.advancePC) := by
  change (if s.pstate.c && !s.pstate.z then _ else _) = _
  rw [flags, compare_carry, compare_zero]
  rcases Nat.lt_trichotomy y.toNat x.toNat with lt | eq | gt
  · have ne : x ≠ y := fun signedEq => by simp [signedEq] at lt
    simp [lt, Nat.le_of_lt lt, ne]
  · have eq' : x = y := BitVec.eq_of_toNat_eq eq.symm
    simp [eq', eq]
  · simp [Nat.not_le_of_gt gt, Nat.not_lt_of_gt gt]

@[simp] theorem branch_lo (base : BitVec 64) (s : State) (x y d : BitVec 64)
    (flags : s.pstate = compareFlags x y) :
    (program base).evalInst (.bCond .CC d) s =
      (if x.toNat < y.toNat then s.setPC (s.pc + d) else s.advancePC) := by
  change (if !s.pstate.c then _ else _) = _
  rw [flags, compare_carry]
  by_cases below : x.toNat < y.toNat
  · simp [below, show ¬ y.toNat ≤ x.toNat by omega]
  · simp [below, show y.toNat ≤ x.toNat by omega]

@[simp] theorem branch_hi_compared (base : BitVec 64) (s : State) (x y d : BitVec 64) :
    (program base).evalInst (.bCond .HI d) ((s.setPState (compareFlags x y)).advancePC) =
      (if y.toNat < x.toNat then (s.setPState (compareFlags x y)).setPC (s.pc + 4 + d)
       else (s.setPState (compareFlags x y)).advancePC.advancePC) := by
  rw [branch_hi base _ x y d (by rfl)]
  split <;> rfl

@[simp] theorem branch_lo_compared (base : BitVec 64) (s : State) (x y d : BitVec 64) :
    (program base).evalInst (.bCond .CC d) ((s.setPState (compareFlags x y)).advancePC) =
      (if x.toNat < y.toNat then (s.setPState (compareFlags x y)).setPC (s.pc + 4 + d)
       else (s.setPState (compareFlags x y)).advancePC.advancePC) := by
  rw [branch_lo base _ x y d (by rfl)]
  split <;> rfl

@[simp] theorem branch_zero (base : BitVec 64) (s : State) (r : Reg) (d : BitVec 64) :
    (program base).evalInst (.cbz .W64 false r d) s =
      (if s.readReg64 r = 0 then s.setPC (s.pc + d) else s.advancePC) := by
  change (if (s.readReg64 r == 0) then _ else _) = _
  simp

@[simp] theorem move (base : BitVec 64) (s : State) (r : Reg) (n : BitVec 16) (shift : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVZ r n shift) s =
      (s.writeReg64 r (n.setWidth 64 <<< shift)).advancePC := by
  rfl

@[simp] theorem and_imm (base : BitVec 64) (s : State) (rd rn : Reg) (mask : BitVec 64) :
    (program base).evalInst (.logicalImm .W64 .AND rd rn mask) s =
      (s.writeReg64 rd (s.readReg64 rn &&& mask)).advancePC := by
  rfl

@[simp] theorem madd (base : BitVec 64) (s : State) (rd rn rm ra : Reg) :
    (program base).evalInst (.dataProc3 .W64 .MADD rd rn rm ra) s =
      (s.writeReg64 rd (s.readReg64 ra + s.readReg64 rn * s.readReg64 rm)).advancePC := by
  rfl

@[simp] theorem store (base : BitVec 64) (s : State) (rd rn : Reg) (disp : BitVec 64)
    (notSP : rn ≠ .sp) (grant : s.mem.canWrite (s.readReg64 rn + disp) 8 = true) :
    (program base).evalInst (.str .X64 rd (.Offset rn disp)) s =
      (s.setMem (s.mem.write64 (s.readReg64 rn + disp) (s.readReg64 rd))).advancePC := by
  cases rn with
  | sp => exact False.elim (notSP rfl)
  | xzr =>
      simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized, grant]
  | gpr idx =>
      simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized, grant]

@[simp] theorem ret (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by
  rfl

end Libp2p.ShellLayout.ARM64
