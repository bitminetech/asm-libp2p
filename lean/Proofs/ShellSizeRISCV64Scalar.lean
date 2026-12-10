import Proofs.ShellSizeRISCV64RAM

namespace Libp2p.ShellSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem scalar_3 (s : Machine) :
    (executeScalar (siteAt 3).scalar).run s =
      .ok (.Retire_Success ()) (put s .x5 (65536#64)) := by
  apply execute_lui
  rfl

theorem scalar_5 (s : Machine) :
    (executeScalar (siteAt 5).scalar).run s =
      .ok (.Retire_Success ()) (put s .x5 (4096#64)) := by
  apply execute_lui
  rfl

theorem scalar_7 (s : Machine) :
    (executeScalar (siteAt 7).scalar).run s =
      .ok (.Retire_Success ()) (put s .x5 (1073741824#64)) := by
  apply execute_lui
  rfl

theorem scalar_9 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x13 = some x) :
    (executeScalar (siteAt 9).scalar).run s =
      .ok (.Retire_Success ()) (put s .x13 (x + 7#64)) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x at_x]
  · rfl

theorem scalar_10 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x13 = some x) :
    (executeScalar (siteAt 10).scalar).run s =
      .ok (.Retire_Success ()) (put s .x13 (x &&& 0xfffffffffffffff8#64)) := by
  apply execute_andi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x at_x]
  · rfl

theorem scalar_11 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x13 = some x) :
    (executeScalar (siteAt 11).scalar).run s =
      .ok (.Retire_Success ()) (put s .x14 (x + 32#64)) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x at_x]
  · rfl

theorem scalar_12 (s : Machine) :
    (executeScalar (siteAt 12).scalar).run s =
      .ok (.Retire_Success ()) (put s .x15 (264#64)) := by
  apply execute_addi (value := 0#64)
  · rfl
  · rfl

theorem scalar_13 (s : Machine) (x : BitVec 64)
    (at_x : s.regs.get? .x12 = some x) :
    (executeScalar (siteAt 13).scalar).run s =
      .ok (.Retire_Success ()) (put s .x16 (x + 24#64)) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x at_x]
  · rfl

theorem scalar_14 (s : Machine) :
    (executeScalar (siteAt 14).scalar).run s =
      .ok (.Retire_Success ()) (put s .x5 (16#64)) := by
  apply execute_addi (value := 0#64)
  · rfl
  · rfl

theorem scalar_15 (s : Machine) (x y : BitVec 64)
    (at_x : s.regs.get? .x16 = some x)
    (at_y : s.regs.get? .x5 = some y) :
    (executeScalar (siteAt 15).scalar).run s =
      .ok (.Retire_Success ()) (put s .x16 (x * y)) := by
  apply execute_multiply (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 x at_x]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 y at_y]
  · rfl

theorem scalar_16 (s : Machine) (x y : BitVec 64)
    (at_x : s.regs.get? .x16 = some x)
    (at_y : s.regs.get? .x15 = some y) :
    (executeScalar (siteAt 16).scalar).run s =
      .ok (.Retire_Success ()) (put s .x16 (x + y)) := by
  apply execute_add (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 x at_x]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 y at_y]
  · rfl

theorem scalar_17 (s : Machine) (x y : BitVec 64)
    (at_x : s.regs.get? .x12 = some x)
    (at_y : s.regs.get? .x14 = some y) :
    (executeScalar (siteAt 17).scalar).run s =
      .ok (.Retire_Success ()) (put s .x17 (x * y)) := by
  apply execute_multiply (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x at_x]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 y at_y]
  · rfl

theorem scalar_18 (s : Machine) (x y : BitVec 64)
    (at_x : s.regs.get? .x17 = some x)
    (at_y : s.regs.get? .x16 = some y) :
    (executeScalar (siteAt 18).scalar).run s =
      .ok (.Retire_Success ()) (put s .x17 (x + y)) := by
  apply execute_add (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 x at_x]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 y at_y]
  · rfl

theorem scalar_20 (s : Machine) :
    (executeScalar (siteAt 20).scalar).run s =
      .ok (.Retire_Success ()) (put s .x10 (0#64)) := by
  apply execute_addi (value := 0#64)
  · rfl
  · rfl

theorem scalar_22 (s : Machine) :
    (executeScalar (siteAt 22).scalar).run s =
      .ok (.Retire_Success ()) (put s .x10 (2#64)) := by
  apply execute_addi (value := 0#64)
  · rfl
  · rfl

end Libp2p.ShellSize.RISCV64
