import Proofs.SeenArgsRISCV64Fetch

namespace Libp2p.SeenArgs.RISCV64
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

theorem execute_store_value (s after : Machine) (word : BitVec 64) (dst : regidx)
    (known : (rX_bits (.Regidx 15)).run s = .ok word s)
    (write : (vmem_write dst 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 15) dst 8).run s =
      .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low, write]
  rfl

theorem execute_slli1 (s after : Machine) (value : BitVec 64)
    (read : (rX_bits (.Regidx 15)).run s = .ok value s)
    (write : (wX_bits (.Regidx 15) (value <<< (1 : Nat))).run s = .ok () after) :
    (execute_SHIFTIOP 1 (.Regidx 15) (.Regidx 15) .SLLI).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (1 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) =
        value <<< (1 : Nat) := by rfl
  erw [bits, write]
  rfl

end Libp2p.SeenArgs.RISCV64
