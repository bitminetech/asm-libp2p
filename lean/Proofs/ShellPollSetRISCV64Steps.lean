import Proofs.ShellPollSetRISCV64Decode
import Proofs.VarintLengthRISCV64

namespace Libp2p.ShellPollSet.RISCV64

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

theorem execute_store_value (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x10 = some word)
    (write : (vmem_write (.Regidx 13) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 10) (.Regidx 13) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 10)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

theorem execute_shift_left (s : Machine) (a : BitVec 64) (known : s.regs.get? .x12 = some a) :
    (execute_SHIFTIOP 3 (.Regidx 12) (.Regidx 12) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x12 (a <<< 3)) := by
  have read : (rX_bits (.Regidx 12)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl


theorem execute_shift_events (s : Machine) (a : BitVec 64) (known : s.regs.get? .x11 = some a) :
    (execute_SHIFTIOP 32 (.Regidx 11) (.Regidx 11) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x11 (a <<< 32)) := by
  have read : (rX_bits (.Regidx 11)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl


theorem execute_load_events (s : Machine) (word : BitVec 16)
    (read : (vmem_read (.Regidx 11) 0#64 2 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 (.Regidx 11) (.Regidx 11) true 2).run s =
      .ok (.Retire_Success ()) (put s .x11 (word.setWidth 64)) := by
  have asserted : ((LeanRV64D.assert (2 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, RETIRE_SUCCESS]
  erw [read]
  rfl
theorem execute_load_socket (s : Machine) (word : BitVec 32)
    (read : (vmem_read (.Regidx 10) 0#64 4 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 (.Regidx 10) (.Regidx 10) true 4).run s =
      .ok (.Retire_Success ()) (put s .x10 (word.setWidth 64)) := by
  have asserted : ((LeanRV64D.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, RETIRE_SUCCESS]
  erw [read]
  rfl
theorem execute_load_index (s : Machine) (word : BitVec 64)
    (read : (vmem_read (.Regidx 12) 0#64 8 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 (.Regidx 12) (.Regidx 12) false 8).run s =
      .ok (.Retire_Success ()) (put s .x12 word) := by
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, RETIRE_SUCCESS]
  erw [read]
  change EStateM.Result.ok _ (put s .x12 (word.signExtend 64)) = _
  simp

theorem execute_or (s : Machine) (x y : BitVec 64)
    (readX : s.regs.get? .x10 = some x) (readY : s.regs.get? .x11 = some y) :
    (execute_RTYPE (.Regidx 11) (.Regidx 10) (.Regidx 10) .OR).run s =
      .ok (.Retire_Success ()) (put s .x10 (x ||| y)) := by
  have left : (rX_bits (.Regidx 10)).run s = .ok x s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 x readX]
  have right : (rX_bits (.Regidx 11)).run s = .ok y s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 y readY]
  simp only [execute_RTYPE, run_bind, left, right, run_pure, RETIRE_SUCCESS]
  rfl

theorem packed_or (socket : BitVec 32) (events : BitVec 16) :
    socket.setWidth 64 ||| (events.setWidth 64 <<< 32) =
      0#16 ++ events ++ socket := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_zero]
  by_cases low : i < 32
  · simp [low, hi]
  · have h : 32 ≤ i := by omega
    have bound : i - 32 < 64 := by omega
    simp [low, h, hi, bound]
    by_cases mid : i - 32 < 16
    · simp [mid]
    · simp [mid, BitVec.getLsbD_of_ge _ _ (show 16 ≤ i - 32 by omega)]

end Libp2p.ShellPollSet.RISCV64
