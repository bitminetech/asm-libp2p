import Proofs.ShellSizeRISCV64Decode

namespace Libp2p.ShellSize.RISCV64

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

theorem execute_load (s : Machine) (offset : BitVec 12) (dst : regidx)
    (word : BitVec 64) (after : Machine)
    (target : (wX_bits dst word).run s = .ok () after)
    (read : (vmem_read (.Regidx 10) (sign_extend (m := 64) offset) 8
      (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD offset (.Regidx 10) dst false 8).run s =
      .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  simp only [execute_LOAD, run_bind, asserted, read, extension, target, run_pure, RETIRE_SUCCESS]

private theorem low_product (x y : BitVec 64) :
    mult_to_bits_half .Signed .Signed x y .Low = x * y := by
  have truncate_product (n : Int) :
      ((BitVec.ofInt 129 n).extractLsb' 0 128).extractLsb' 0 64 = BitVec.ofInt 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofInt]
    omega
  change ((BitVec.ofInt 129 (x.toInt * y.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  rw [truncate_product, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem execute_multiply (s : Machine) (left right dest : regidx)
    (x y : BitVec 64) (after : Machine)
    (read₁ : (rX_bits left).run s = .ok x s)
    (read₂ : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dest (x * y)).run s = .ok () after) :
    (execute_MUL right left dest
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }).run s =
        .ok (.Retire_Success ()) after := by
  simp only [execute_MUL, run_bind, read₁, read₂, run_pure, RETIRE_SUCCESS]
  have result : mult_to_bits_half (l := LeanRV64D.Functions.xlen) .Signed .Signed x y .Low = x * y := low_product x y
  rw [result, write]

theorem execute_add (s : Machine) (left right dest : regidx)
    (x y : BitVec 64) (after : Machine)
    (read₁ : (rX_bits left).run s = .ok x s)
    (read₂ : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dest (x + y)).run s = .ok () after) :
    (execute_RTYPE right left dest .ADD).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, read₁, read₂, write, run_pure, RETIRE_SUCCESS]

theorem execute_lui (s : Machine) (dest : regidx) (imm : BitVec 20)
    (after : Machine)
    (write : (wX_bits dest (sign_extend (m := 64) (imm ++ 0#12))).run s =
      .ok () after) :
    (execute_UTYPE imm dest .LUI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_UTYPE, run_bind, run_pure, write, RETIRE_SUCCESS]

end Libp2p.ShellSize.RISCV64
