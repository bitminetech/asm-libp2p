import Proofs.HandleRISCV64Fetch
import Proofs.WakeAtRISCV64Steps
import Proofs.WakeAtRISCV64RAM
import Models.Handle

namespace Libp2p.Handle.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.WakeAt.RISCV64 (run_read)

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem execute_load (s : Machine) (disp : BitVec 12) (src dst : regidx)
    (word : BitVec 64) (after : Machine)
    (target : (wX_bits dst word).run s = .ok () after)
    (read : (vmem_read src (sign_extend (m := 64) disp) 8
      (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD disp src dst false 8).run s =
      .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  simp only [execute_LOAD, run_bind, asserted, read, extension, target, run_pure, RETIRE_SUCCESS]

theorem execute_store_value (s after : Machine) (word : BitVec 64)
    (known : (rX_bits (.Regidx 14)).run s = .ok word s)
    (write : (vmem_write (.Regidx 12) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 14) (.Regidx 12) 8).run s =
      .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low, write]
  rfl


set_option linter.unusedSimpArgs false in
theorem execute_slli (s after : Machine) (src dst : regidx) (amount : BitVec 6) (value : BitVec 64)
    (supported : amount = 27#6 ∨ amount = 32#6)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value <<< amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb amount (Int.ofNat Functions.log2_xlen - 1).toNat 0) = value <<< amount.toNat := by
    rcases supported with rfl | rfl <;> rfl
  erw [bits]
  erw [write]
  rfl

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (32 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 32 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (32 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (32 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

end Libp2p.Handle.RISCV64
