import Proofs.BackoffSecsRISCV64Decode
import Proofs.BackoffSecs
import Proofs.ShellSizeRISCV64RAM

noncomputable section

namespace Libp2p.BackoffSecs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.ShellSize.RISCV64 (execute_addi execute_lui execute_multiply execute_add)

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg Sail.ConcurrencyInterfaceV1.PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

private theorem high_product (x y : BitVec 64) :
    mult_to_bits_half .Unsigned .Unsigned x y .High = highProduct x y := by
  change (((BitVec.ofInt 129 (Int.ofNat x.toNat * Int.ofNat y.toNat)).extractLsb' 0 128).extractLsb' 64 64) = _
  apply BitVec.eq_of_toNat_eq
  rw [highProduct_value]
  have natProduct : Int.ofNat x.toNat * Int.ofNat y.toNat = Int.ofNat (x.toNat * y.toNat) := rfl
  rw [natProduct]
  have productFits : x.toNat * y.toNat < 2 ^ 128 := by
    have first := Nat.mul_le_mul_right y.toNat (Nat.le_of_lt x.isLt)
    have second := Nat.mul_lt_mul_of_pos_left y.isLt (by decide : 0 < 2 ^ 64)
    exact (show 2 ^ 64 * 2 ^ 64 = (2 ^ 128 : Nat) by decide) ▸ Nat.lt_of_le_of_lt first second
  have highFits : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64) |>.2 productFits
  have intBound : Int.ofNat (x.toNat * y.toNat) < Int.ofNat (2 ^ 129) := by
    exact Int.ofNat_lt.mpr (Nat.lt_trans productFits (by decide : 2 ^ 128 < 2 ^ 129))
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have rem : Int.ofNat (x.toNat * y.toNat) % (↑(2 ^ 129 : Nat) : Int) =
      Int.ofNat (x.toNat * y.toNat) := Int.emod_eq_of_lt (Int.natCast_nonneg _) intBound
  rw [rem]
  change x.toNat * y.toNat % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt productFits, Nat.mod_eq_of_lt highFits]

theorem execute_high (s : Machine) (left right dest : regidx) (x y : BitVec 64)
    (readLeft : (rX_bits left).run s = .ok x s)
    (readRight : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dest (highProduct x y)).run s = .ok () (put s .x6 (highProduct x y))) :
    (execute_MUL right left dest ⟨.High, .Unsigned, .Unsigned⟩).run s =
      .ok (.Retire_Success ()) (put s .x6 (highProduct x y)) := by
  simp only [execute_MUL, run_bind, readLeft, readRight, run_pure, RETIRE_SUCCESS]
  have result : mult_to_bits_half (l := LeanRV64D.Functions.xlen) .Unsigned .Unsigned x y .High =
      highProduct x y := high_product x y
  rw [result, write]

private theorem shift_right (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x >>> amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_right x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x >>> amount.toNat := by
    change x >>> (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

private theorem shift_left (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x <<< amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_left x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x <<< amount.toNat := by
    change x <<< (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

private theorem sltu (s : Machine) (left right dest : regidx) (x y : BitVec 64)
    (readLeft : (rX_bits left).run s = .ok x s)
    (readRight : (rX_bits right).run s = .ok y s)
    (after : Machine)
    (write : (wX_bits dest (if x.toNat < y.toNat then 1 else 0)).run s = .ok () after) :
    (execute_RTYPE right left dest .SLTU).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readLeft, readRight, run_pure, RETIRE_SUCCESS]
  have bit : zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y)) =
      (if x.toNat < y.toNat then 1 else 0) := by
    have compare : zopz0zI_u x y = decide (x.toNat < y.toNat) := by
      change decide (Int.ofNat x.toNat < Int.ofNat y.toNat) = _
      by_cases h : x.toNat < y.toNat
      · have yes : decide (Int.ofNat x.toNat < Int.ofNat y.toNat) = true :=
          decide_eq_true (Int.ofNat_lt.mpr h)
        exact yes.trans (decide_eq_true h).symm
      · have no : decide (Int.ofNat x.toNat < Int.ofNat y.toNat) = false :=
          decide_eq_false (fun lt => h (Int.ofNat_lt.mp lt))
        exact no.trans (decide_eq_false h).symm
    rw [compare]
    by_cases less : x.toNat < y.toNat <;>
      simp only [less, decide_true, decide_false, if_true, if_false] <;> rfl
  rw [bit, write]

theorem scalar_1 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x5 = some x) :
    (executeScalar (siteAt 1).scalar).run s =
      .ok (.Retire_Success ()) (put s .x6 (x >>> (3 : Nat))) := by
  apply shift_right (x := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 x at_x]
  · rfl

theorem scalar_2 (s : Machine) :
    (executeScalar (siteAt 2).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 (0x10625000#64)) := by
  apply execute_lui
  rfl

theorem scalar_3 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x7 = some x) :
    (executeScalar (siteAt 3).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 (x + (-557 : BitVec 64))) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 x at_x]
  · rfl

theorem scalar_4 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x7 = some x) :
    (executeScalar (siteAt 4).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 (x <<< (15 : Nat))) := by
  apply shift_left (x := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 x at_x]
  · rfl

theorem scalar_5 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x7 = some x) :
    (executeScalar (siteAt 5).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 (x + (-1835 : BitVec 64))) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 x at_x]
  · rfl

theorem scalar_6 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x7 = some x) :
    (executeScalar (siteAt 6).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 (x <<< (18 : Nat))) := by
  apply shift_left (x := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 x at_x]
  · rfl

theorem scalar_7 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x7 = some x) :
    (executeScalar (siteAt 7).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 (x + (-2048 : BitVec 64))) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 x at_x]
  · rfl

theorem scalar_8 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x7 = some x) :
    (executeScalar (siteAt 8).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 (x + (-49 : BitVec 64))) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 x at_x]
  · rfl

theorem scalar_9 (s : Machine) (x y : BitVec 64)
    (at_x : s.regs.get? .x6 = some x)
    (at_y : s.regs.get? .x7 = some y) :
    (executeScalar (siteAt 9).scalar).run s =
      .ok (.Retire_Success ()) (put s .x6 (highProduct x y)) := by
  apply execute_high (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 x at_x]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 y at_y]
  · rfl

theorem scalar_10 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x6 = some x) :
    (executeScalar (siteAt 10).scalar).run s =
      .ok (.Retire_Success ()) (put s .x6 (x >>> (4 : Nat))) := by
  apply shift_right (x := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 x at_x]
  · rfl

theorem scalar_11 (s : Machine) :
    (executeScalar (siteAt 11).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 (1000#64)) := by
  apply execute_addi (value := 0#64)
  · rfl
  · rfl

theorem scalar_12 (s : Machine) (x y : BitVec 64)
    (at_x : s.regs.get? .x6 = some x)
    (at_y : s.regs.get? .x7 = some y) :
    (executeScalar (siteAt 12).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 (x * y)) := by
  apply execute_multiply (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 x at_x]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 y at_y]
  · rfl

theorem scalar_13 (s : Machine) (x y : BitVec 64)
    (at_x : s.regs.get? .x7 = some x)
    (at_y : s.regs.get? .x5 = some y) :
    (executeScalar (siteAt 13).scalar).run s =
      .ok (.Retire_Success ()) (put s .x7 ((if x.toNat < y.toNat then 1 else 0))) := by
  apply sltu (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 x at_x]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 y at_y]
  · rfl

theorem scalar_14 (s : Machine) (x y : BitVec 64)
    (at_x : s.regs.get? .x6 = some x)
    (at_y : s.regs.get? .x7 = some y) :
    (executeScalar (siteAt 14).scalar).run s =
      .ok (.Retire_Success ()) (put s .x6 (x + y)) := by
  apply execute_add (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 x at_x]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 y at_y]
  · rfl

theorem scalar_16 (s : Machine) :
    (executeScalar (siteAt 16).scalar).run s =
      .ok (.Retire_Success ()) (put s .x10 (0#64)) := by
  apply execute_addi (value := 0#64)
  · rfl
  · rfl

theorem execute_store (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x6 = some word)
    (write : (vmem_write (.Regidx 11) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 6) (.Regidx 11) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 6)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

end Libp2p.BackoffSecs.RISCV64
