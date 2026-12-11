import Proofs.RoomRISCV64Decode
import Proofs.RoomReference
import Proofs.VarintLengthRISCV64

namespace Libp2p.Room.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem execute_store_value (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x5 = some word)
    (write : (vmem_write (.Regidx 12) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 5) (.Regidx 12) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 5)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

def borrow (x y : BitVec 64) : BitVec 64 := if x < y then 1 else 0

private theorem saturating_zero (y : BitVec 64) : saturatingSub 0 y = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [saturatingSub_toNat]
  exact Nat.zero_sub y.toNat

set_option linter.unusedSimpArgs false in
private theorem masked_subtractions (size fixed count reserve : BitVec 64) :
    let afterHeader := size - fixed
    let afterCount := afterHeader - count
    let failed := (borrow size fixed ||| borrow afterHeader count) ||| borrow afterCount reserve
    (afterCount - reserve) &&& (failed + (-1 : BitVec 64)) =
      saturatingSub (saturatingSub (saturatingSub size fixed) count) reserve := by
  dsimp only
  by_cases first : size < fixed
  · have empty : saturatingSub size fixed = 0 := if_pos first
    rw [empty, saturating_zero, saturating_zero]
    by_cases second : size - fixed < count <;>
      by_cases third : size - fixed - count < reserve <;>
      simp only [borrow, first, second, third, if_true, if_false] <;>
      exact BitVec.and_zero
  · have remain : saturatingSub size fixed = size - fixed := if_neg first
    rw [remain]
    by_cases second : size - fixed < count
    · have empty : saturatingSub (size - fixed) count = 0 := if_pos second
      rw [empty, saturating_zero]
      by_cases third : size - fixed - count < reserve <;>
        simp only [borrow, first, second, third, if_true, if_false] <;>
        exact BitVec.and_zero
    · by_cases third : size - fixed - count < reserve
      · simp only [borrow, saturatingSub, first, second, third, if_true, if_false]
        exact BitVec.and_zero
      · simp only [borrow, saturatingSub, first, second, third, if_false]
        exact BitVec.and_allOnes

theorem masked_room (h : Sizing) :
    let afterHeader := h.size - 24
    let afterCount := afterHeader - h.count
    let failed := (borrow h.size 24 ||| borrow afterHeader h.count) ||| borrow afterCount h.reserve
    (afterCount - h.reserve) &&& (failed + (-1 : BitVec 64)) = reference h := by
  rw [← saturatingSub_room]
  exact masked_subtractions h.size 24 h.count h.reserve

theorem execute_sltiu (s after : Machine) (src dst : regidx) (imm : BitVec 12) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (borrow value (sign_extend (m := 64) imm))).run s = .ok () after) :
    (execute_ITYPE imm src dst .SLTIU).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, read, run_pure, RETIRE_SUCCESS]
  let rhs := sign_extend (m := 64) imm
  have same : zero_extend (m := 64) (bool_to_bit (zopz0zI_u value rhs)) = borrow value rhs := by
    change zero_extend (m := 64) (bool_to_bit (Int.ofNat value.toNat <b Int.ofNat rhs.toNat)) = _
    unfold borrow
    by_cases small : value.toNat < rhs.toNat
    · have test : (Int.ofNat value.toNat <b Int.ofNat rhs.toNat) = true := by simp [small]
      rw [if_pos (BitVec.lt_def.mpr small), test]
      rfl
    · have test : (Int.ofNat value.toNat <b Int.ofNat rhs.toNat) = false := by simp [small]
      rw [if_neg (fun h => small (BitVec.lt_def.mp h)), test]
      rfl
  rw [same, write]

theorem execute_sub (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (x - y)).run s = .ok () after) :
    (execute_RTYPE right left dst .SUB).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS, write]

theorem execute_or (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (x ||| y)).run s = .ok () after) :
    (execute_RTYPE right left dst .OR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS, write]

theorem execute_and (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (x &&& y)).run s = .ok () after) :
    (execute_RTYPE right left dst .AND).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS, write]

theorem execute_sltu (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (borrow x y)).run s = .ok () after) :
    (execute_RTYPE right left dst .SLTU).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS]
  have same : zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y)) = borrow x y := by
    change zero_extend (m := 64) (bool_to_bit (Int.ofNat x.toNat <b Int.ofNat y.toNat)) = _
    unfold borrow
    by_cases small : x.toNat < y.toNat
    · have test : (Int.ofNat x.toNat <b Int.ofNat y.toNat) = true := by simp [small]
      rw [if_pos (BitVec.lt_def.mpr small), test]
      rfl
    · have test : (Int.ofNat x.toNat <b Int.ofNat y.toNat) = false := by simp [small]
      rw [if_neg (fun h => small (BitVec.lt_def.mp h)), test]
      rfl
  rw [same, write]

end Libp2p.Room.RISCV64
