import Proofs.QReasonRISCV64Decode
import Proofs.ShellSizeRISCV64RAM
import Proofs.RoomRISCV64Steps

noncomputable section

namespace Libp2p.QReason.RISCV64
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

private theorem xor_imm (s : Machine) (imm : BitVec 12) (dst : regidx) (x : BitVec 64)
    (read : (rX_bits (.Regidx 12)).run s = .ok x s)
    (after : Machine)
    (write : (wX_bits dst (x ^^^ sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm (.Regidx 12) dst .XORI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, read, run_pure, RETIRE_SUCCESS, write]

private theorem borrow_one (x : BitVec 64) :
    Room.RISCV64.borrow x 1 = (if x = 0 then 1 else 0) := by
  have test : x < 1#64 ↔ x = 0#64 := by
    rw [BitVec.lt_def]
    constructor
    · intro lt
      apply BitVec.eq_of_toNat_eq
      change x.toNat < 1 at lt
      change x.toNat = 0
      omega
    · intro eq
      rw [eq]
      decide +kernel
  change (if x < 1#64 then 1#64 else 0#64) = (if x = 0#64 then 1#64 else 0#64)
  by_cases eq : x = 0#64
  · rw [if_pos (test.mpr eq), if_pos eq]
  · rw [if_neg (fun lt => eq (test.mp lt)), if_neg eq]

theorem scalar_1 (s : Machine) (x : BitVec 64) (atx : s.regs.get? .x12 = some x) :
    (executeScalar (siteAt 1).scalar).run s =
      .ok (.Retire_Success ()) (put s .x13 (x ^^^ 6#64)) := by
  apply xor_imm (x := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x atx]
  · rfl

theorem scalar_3 (s : Machine) (x : BitVec 64) (atx : s.regs.get? .x12 = some x) :
    (executeScalar (siteAt 3).scalar).run s =
      .ok (.Retire_Success ()) (put s .x14 (x ^^^ 8#64)) := by
  apply xor_imm (x := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x atx]
  · rfl

theorem scalar_7 (s : Machine) (x : BitVec 64) (atx : s.regs.get? .x12 = some x) :
    (executeScalar (siteAt 7).scalar).run s =
      .ok (.Retire_Success ()) (put s .x14 (x ^^^ 4#64)) := by
  apply xor_imm (x := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x atx]
  · rfl

theorem scalar_2 (s : Machine) (x : BitVec 64) (atx : s.regs.get? .x13 = some x) :
    (executeScalar (siteAt 2).scalar).run s =
      .ok (.Retire_Success ()) (put s .x13 (if x = 0 then 1 else 0)) := by
  apply Room.RISCV64.execute_sltiu (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x atx]
  · change (wX_bits (.Regidx 13) (Room.RISCV64.borrow x 1)).run s = _
    rw [borrow_one]
    rfl

theorem scalar_4 (s : Machine) (x : BitVec 64) (atx : s.regs.get? .x14 = some x) :
    (executeScalar (siteAt 4).scalar).run s =
      .ok (.Retire_Success ()) (put s .x14 (if x = 0 then 1 else 0)) := by
  apply Room.RISCV64.execute_sltiu (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 x atx]
  · change (wX_bits (.Regidx 14) (Room.RISCV64.borrow x 1)).run s = _
    rw [borrow_one]
    rfl

theorem scalar_8 (s : Machine) (x : BitVec 64) (atx : s.regs.get? .x14 = some x) :
    (executeScalar (siteAt 8).scalar).run s =
      .ok (.Retire_Success ()) (put s .x14 (if x = 0 then 1 else 0)) := by
  apply Room.RISCV64.execute_sltiu (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 x atx]
  · change (wX_bits (.Regidx 14) (Room.RISCV64.borrow x 1)).run s = _
    rw [borrow_one]
    rfl

theorem scalar_5 (s : Machine) (x : BitVec 64) (atx : s.regs.get? .x14 = some x) :
    (executeScalar (siteAt 5).scalar).run s =
      .ok (.Retire_Success ()) (put s .x14 (x <<< (1 : Nat))) := by
  apply shift_left (x := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 x atx]
  · rfl

theorem scalar_6 (s : Machine) (x y : BitVec 64) (atx : s.regs.get? .x13 = some x) (aty : s.regs.get? .x14 = some y) :
    (executeScalar (siteAt 6).scalar).run s =
      .ok (.Retire_Success ()) (put s .x13 (x + y)) := by
  apply execute_add (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x atx]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 y aty]
  · rfl

theorem scalar_9 (s : Machine) (x y : BitVec 64) (atx : s.regs.get? .x13 = some x) (aty : s.regs.get? .x14 = some y) :
    (executeScalar (siteAt 9).scalar).run s =
      .ok (.Retire_Success ()) (put s .x13 (x - y)) := by
  apply Room.RISCV64.execute_sub (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x atx]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 y aty]
  · rfl

theorem scalar_10 (s : Machine) (x : BitVec 64) (atx : s.regs.get? .x13 = some x) :
    (executeScalar (siteAt 10).scalar).run s =
      .ok (.Retire_Success ()) (put s .x13 (x + 2#64)) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x atx]
  · rfl

theorem scalar_12 (s : Machine) :
    (executeScalar (siteAt 12).scalar).run s = .ok (.Retire_Success ()) (put s .x10 0#64) := by
  apply execute_addi (value := 0#64)
  · rfl
  · rfl

theorem execute_store (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x13 = some word)
    (write : (vmem_write (.Regidx 11) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 13) (.Regidx 11) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 13)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

end Libp2p.QReason.RISCV64
