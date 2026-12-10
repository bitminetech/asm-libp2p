import Models.YamuxHeaderRISCV64

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

/-- A granted eight-byte little-endian load supplies the input value. -/
theorem execute_load_10 (s : Machine) (word : BitVec 64)
    (read : (vmem_read (.Regidx 10) 0#64 8 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 (.Regidx 10) (.Regidx 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 word) := by
  have granted : (vmem_read (.Regidx 10) (sign_extend (m := 64) (0 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok word) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  rw [extension]
  rfl

/-- A granted eight-byte little-endian load supplies the input value. -/
theorem execute_load_11 (s : Machine) (word : BitVec 64)
    (read : (vmem_read (.Regidx 11) 0#64 8 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 (.Regidx 11) (.Regidx 6) false 8).run s =
      .ok (.Retire_Success ()) (put s .x6 word) := by
  have granted : (vmem_read (.Regidx 11) (sign_extend (m := 64) (0 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok word) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  rw [extension]
  rfl

/-- A granted eight-byte little-endian load supplies the input value. -/
theorem execute_load_12 (s : Machine) (word : BitVec 64)
    (read : (vmem_read (.Regidx 12) 0#64 8 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 (.Regidx 12) (.Regidx 7) false 8).run s =
      .ok (.Retire_Success ()) (put s .x7 word) := by
  have granted : (vmem_read (.Regidx 12) (sign_extend (m := 64) (0 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok word) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  rw [extension]
  rfl

/-- A granted eight-byte little-endian load supplies the input value. -/
theorem execute_load_13 (s : Machine) (word : BitVec 64)
    (read : (vmem_read (.Regidx 13) 0#64 8 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 (.Regidx 13) (.Regidx 28) false 8).run s =
      .ok (.Retire_Success ()) (put s .x28 word) := by
  have granted : (vmem_read (.Regidx 13) (sign_extend (m := 64) (0 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok word) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  rw [extension]
  rfl

/-- A continued loop shifts the value right by seven bits. -/
theorem execute_shift_6_8 (s : Machine) (a : BitVec 64) (known : s.regs.get? .x6 = some a) :
    (execute_SHIFTIOP 8 (.Regidx 6) (.Regidx 29) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x29 (a >>> 8)) := by
  have read : (rX_bits (.Regidx 6)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

/-- A continued loop shifts the value right by seven bits. -/
theorem execute_shift_7_24 (s : Machine) (a : BitVec 64) (known : s.regs.get? .x7 = some a) :
    (execute_SHIFTIOP 24 (.Regidx 7) (.Regidx 29) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x29 (a >>> 24)) := by
  have read : (rX_bits (.Regidx 7)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

/-- A continued loop shifts the value right by seven bits. -/
theorem execute_shift_7_16 (s : Machine) (a : BitVec 64) (known : s.regs.get? .x7 = some a) :
    (execute_SHIFTIOP 16 (.Regidx 7) (.Regidx 29) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x29 (a >>> 16)) := by
  have read : (rX_bits (.Regidx 7)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

/-- A continued loop shifts the value right by seven bits. -/
theorem execute_shift_7_8 (s : Machine) (a : BitVec 64) (known : s.regs.get? .x7 = some a) :
    (execute_SHIFTIOP 8 (.Regidx 7) (.Regidx 29) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x29 (a >>> 8)) := by
  have read : (rX_bits (.Regidx 7)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

/-- A continued loop shifts the value right by seven bits. -/
theorem execute_shift_28_24 (s : Machine) (a : BitVec 64) (known : s.regs.get? .x28 = some a) :
    (execute_SHIFTIOP 24 (.Regidx 28) (.Regidx 29) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x29 (a >>> 24)) := by
  have read : (rX_bits (.Regidx 28)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

/-- A continued loop shifts the value right by seven bits. -/
theorem execute_shift_28_16 (s : Machine) (a : BitVec 64) (known : s.regs.get? .x28 = some a) :
    (execute_SHIFTIOP 16 (.Regidx 28) (.Regidx 29) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x29 (a >>> 16)) := by
  have read : (rX_bits (.Regidx 28)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

/-- A continued loop shifts the value right by seven bits. -/
theorem execute_shift_28_8 (s : Machine) (a : BitVec 64) (known : s.regs.get? .x28 = some a) :
    (execute_SHIFTIOP 8 (.Regidx 28) (.Regidx 29) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x29 (a >>> 8)) := by
  have read : (rX_bits (.Regidx 28)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_1 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x5 = some word)
    (write : (vmem_write (.Regidx 14) 1#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 1 (.Regidx 5) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 5)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_2 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x29 = some word)
    (write : (vmem_write (.Regidx 14) 2#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 2 (.Regidx 29) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 29)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_3 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x6 = some word)
    (write : (vmem_write (.Regidx 14) 3#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 3 (.Regidx 6) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 6)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_4 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x29 = some word)
    (write : (vmem_write (.Regidx 14) 4#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 4 (.Regidx 29) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 29)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_5 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x29 = some word)
    (write : (vmem_write (.Regidx 14) 5#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 5 (.Regidx 29) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 29)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_6 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x29 = some word)
    (write : (vmem_write (.Regidx 14) 6#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 6 (.Regidx 29) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 29)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_7 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x7 = some word)
    (write : (vmem_write (.Regidx 14) 7#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 7 (.Regidx 7) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 7)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_8 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x29 = some word)
    (write : (vmem_write (.Regidx 14) 8#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 8 (.Regidx 29) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 29)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_9 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x29 = some word)
    (write : (vmem_write (.Regidx 14) 9#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 9 (.Regidx 29) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 29)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_10 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x29 = some word)
    (write : (vmem_write (.Regidx 14) 10#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 10 (.Regidx 29) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 29)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl
/-- One byte-store instruction follows the granted Sail memory operation. -/
theorem execute_store_byte_11 (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x28 = some word)
    (write : (vmem_write (.Regidx 14) 11#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 11 (.Regidx 28) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 28)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 word known]
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl

theorem execute_store_byte_0 (s after : Machine)
    (write : (vmem_write (.Regidx 14) 0#64 1 0#8 (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 0) (.Regidx 14) 1).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 0)).run s = .ok 0 s := by
    rfl
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl

/-- The compressed status initializer expands to zero in a0. -/
theorem execute_zero (s : Machine) :
    (execute_ITYPE 0 (.Regidx 0) (.Regidx 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 0#64) := rfl

end Libp2p.YamuxHeader.RISCV64
