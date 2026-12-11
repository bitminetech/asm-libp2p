import Proofs.CopyRISCV64Branches

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.RISCV64.LinuxRAM (run_bind run_pure)

set_option linter.unusedSimpArgs false in
private theorem execute_load_value {n : Nat} (s after : Machine) (rs dst : regidx)
    (offset : BitVec 12) (unsigned : Bool) (word : BitVec (8 * n))
    (width : n ≤ 8) (write : (wX_bits dst (extend_value unsigned word)).run s = .ok () after)
    (read : (vmem_read rs (sign_extend (m := 64) offset) n (.Load .Data) false false false).run s =
      .ok (.Ok word) s) :
    (execute_LOAD offset rs dst unsigned n).run s = .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (n ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := by
    have h : n ≤ LeanRV64D.Functions.xlen_bytes := width
    simp [LeanRV64D.assert, PreSail.assert, h]
  simp only [execute_LOAD, run_bind, asserted, read, write, run_pure, RETIRE_SUCCESS]

set_option linter.unusedSimpArgs false in
private theorem execute_store_value (s after : Machine) (rs src : regidx) (offset : BitVec 12)
    (word : BitVec 64) (source : (rX_bits src).run s = .ok word s)
    (write : (vmem_write rs (sign_extend (m := 64) offset) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE offset src rs 8).run s = .ok (.Retire_Success ()) after := by
  have asserted : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, asserted, source, run_pure]
  erw [low, write]
  rfl

set_option linter.unusedSimpArgs false in
private theorem execute_store_byte (s after : Machine) (src : regidx) (word : BitVec 64)
    (offset : BitVec 12) (read : (rX_bits src).run s = .ok word s)
    (write : (vmem_write (.Regidx 12) (sign_extend (m := 64) offset) 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE offset src (.Regidx 12) 1).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      word.truncate 8 := by
    change (word.extractLsb' 0 8).setWidth 8 = word.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

inductive LoadSite : Index → BitVec 12 → regidx → regidx → Bool → Nat → Prop where
  | count : LoadSite 0 40 (.Regidx 10) (.Regidx 5) false 8
  | destinationOffset : LoadSite 1 32 (.Regidx 10) (.Regidx 6) false 8
  | stateExtent : LoadSite 2 16 (.Regidx 10) (.Regidx 29) false 8
  | sourceOffset : LoadSite 6 24 (.Regidx 10) (.Regidx 7) false 8
  | sourceExtent : LoadSite 7 8 (.Regidx 10) (.Regidx 29) false 8
  | mode : LoadSite 8 0 (.Regidx 10) (.Regidx 28) false 8
  | withinExtent : LoadSite 17 16 (.Regidx 10) (.Regidx 29) false 8
  | word : LoadSite 28 0 (.Regidx 11) (.Regidx 30) false 8
  | byte : LoadSite 35 0 (.Regidx 11) (.Regidx 30) true 1

theorem loadEffect {i : Index} {offset : BitVec 12} {ptr dst : regidx} {width : Nat} {unsigned : Bool}
    (which : LoadSite i offset ptr dst unsigned width) {s t : Machine} {bytes : BitVec (8 * width)}
    (read : (vmem_read ptr (sign_extend (m := 64) offset) width (.Load .Data) false false false).run s =
      .ok (.Ok bytes) s)
    (write : (wX_bits dst (extend_value unsigned bytes)).run s = .ok () t) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) t := by
  cases which <;> exact execute_load_value s t _ _ _ _ bytes (by decide) write read

theorem storeWordEffect {s t : Machine} {word : BitVec 64}
    (value : (rX_bits (.Regidx 30)).run s = .ok word s)
    (write : (vmem_write (.Regidx 12) 0#64 8 word (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (executeScalar (siteAt 29).scalar).run s = .ok (.Retire_Success ()) t :=
  execute_store_value s t (.Regidx 12) (.Regidx 30) 0 word value write

theorem storeByteEffect {s t : Machine} {word : BitVec 64}
    (value : (rX_bits (.Regidx 30)).run s = .ok word s)
    (write : (vmem_write (.Regidx 12) 0#64 1 (word.truncate 8) (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (executeScalar (siteAt 36).scalar).run s = .ok (.Retire_Success ()) t :=
  execute_store_byte s t (.Regidx 30) word 0 value write

end Libp2p.Copy.RISCV64
