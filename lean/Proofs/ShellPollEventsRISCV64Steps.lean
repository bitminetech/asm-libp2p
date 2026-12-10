import Proofs.ShellPollEventsRISCV64Decode
import Proofs.VarintLengthRISCV64

namespace Libp2p.ShellPollEvents.RISCV64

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
    (write : (vmem_write (.Regidx 12) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 10) (.Regidx 12) 8).run s =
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

theorem execute_shift_left (s : Machine) (a : BitVec 64) (known : s.regs.get? .x10 = some a) :
    (execute_SHIFTIOP 3 (.Regidx 10) (.Regidx 10) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x10 (a <<< 3)) := by
  have read : (rX_bits (.Regidx 10)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl


theorem execute_load_field (s : Machine) (word : BitVec 16)
    (read : (vmem_read (.Regidx 11) 6#64 2 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 6 (.Regidx 11) (.Regidx 10) true 2).run s =
      .ok (.Retire_Success ()) (put s .x10 (word.setWidth 64)) := by
  have asserted : ((LeanRV64D.assert (2 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, RETIRE_SUCCESS]
  erw [read]
  rfl

end Libp2p.ShellPollEvents.RISCV64
