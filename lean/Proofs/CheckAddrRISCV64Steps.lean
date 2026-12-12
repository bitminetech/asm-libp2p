import Proofs.CheckAddrRISCV64Fetch
import Reference.CheckAddr

namespace Libp2p.CheckAddr.RISCV64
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

theorem shift_right (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x >>> amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_right x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x >>> amount.toNat := by
    change x >>> (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

theorem shift_left (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x <<< amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_left x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x <<< amount.toNat := by
    change x <<< (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

theorem execute_xori (s after : Machine) (src dst : regidx) (imm : BitVec 12) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value ^^^ sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst .XORI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, read, write, run_pure, RETIRE_SUCCESS]

end Libp2p.CheckAddr.RISCV64
