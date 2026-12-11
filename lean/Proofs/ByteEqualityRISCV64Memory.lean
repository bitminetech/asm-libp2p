import Proofs.ByteEqualityRISCV64Fetch
import Proofs.ZeroRISCV64Memory

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline (Address)
open Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (executeScalar readRAM UserRAM)
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite patchWord)
open Libp2p.Zero.RISCV64 (wordStoreRAM)

def staged (base : Address) (i : Index) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base i)

structure CodeAt (mapping : LinuxMapping) (base : Address) (i : Index) (s : Machine) : Prop where
  image : ImageMapped mapping base
  baseEven : base.toNat % 2 = 0
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  pc : s.regs.get? .PC = some (sitePC base i)
  word : OrdinaryRead mapping s (sitePC base i) 4 (.InstructionFetch ())
  lower : OrdinaryRead mapping s (sitePC base i) 2 (.InstructionFetch ())
  higher : OrdinaryRead mapping s (sitePC base i + 2#64) 2 (.InstructionFetch ())

theorem CodeAt.linear {mapping : LinuxMapping} {base : Address} {i : Index} {s updated : Machine}
    (code : CodeAt mapping base i s)
    (effect : (executeScalar (siteAt i).scalar).run (staged base i s) = .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some (sequentialTarget base i)) :
    Fetched base i s (put updated .PC (sequentialTarget base i)) :=
  fetchAndRetire code.image code.baseEven code.compressed code.landing code.pc
    code.word code.lower code.higher effect atNext

inductive LoadSite : Index → BitVec 12 → regidx → Prop where
  | leftExtent : LoadSite 0 0 (.Regidx 5)
  | leftOffset : LoadSite 1 8 (.Regidx 6)
  | count : LoadSite 4 32 (.Regidx 7)
  | rightExtent : LoadSite 7 16 (.Regidx 5)
  | rightOffset : LoadSite 8 24 (.Regidx 6)

inductive PayloadLoadSite : Index → regidx → regidx → Prop where
  | left : PayloadLoadSite 17 (.Regidx 11) (.Regidx 5)
  | right : PayloadLoadSite 18 (.Regidx 12) (.Regidx 6)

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

theorem loadFetched {mapping : LinuxMapping} {base address job : Address}
    {s updated : Machine} {i : Index} {offset : BitVec 12} {dst : regidx}
    (code : CodeAt mapping base i s) (which : LoadSite i offset dst)
    (known : (rX_bits (.Regidx 10)).run (staged base i s) = .ok job (staged base i s))
    (sum : job + sign_extend (m := 64) offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run (staged base i s) =
      .ok (.Virtaddr address) (staged base i s))
    (grant : OrdinaryRead mapping (staged base i s) address 8 (.Load .Data))
    (profile : UserRAM (staged base i s)) (aligned : address.toNat % 8 = 0)
    (write : (wX_bits dst (extend_value false (mappedBytes mapping address 8))).run
      (staged base i s) = .ok () updated)
    (next : updated.regs.get? .nextPC = some (sequentialTarget base i)) :
    Fetched base i s (put updated .PC (sequentialTarget base i)) := by
  apply code.linear _ next
  have read := readRAM known sum unmasked grant profile (Or.inr rfl) (fun _ => aligned)
  have effect := execute_load_value _ _ _ _ offset false _ (by decide) write read
  cases which <;> exact effect

theorem payloadLoadFetched {mapping : LinuxMapping} {base address : Address}
    {s updated : Machine} {i : Index} {src dst : regidx}
    (code : CodeAt mapping base i s) (which : PayloadLoadSite i src dst)
    (known : (rX_bits src).run (staged base i s) = .ok address (staged base i s))
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run (staged base i s) =
      .ok (.Virtaddr address) (staged base i s))
    (grant : OrdinaryRead mapping (staged base i s) address 1 (.Load .Data))
    (profile : UserRAM (staged base i s))
    (write : (wX_bits dst (extend_value true (mappedBytes mapping address 1))).run
      (staged base i s) = .ok () updated)
    (next : updated.regs.get? .nextPC = some (sequentialTarget base i)) :
    Fetched base i s (put updated .PC (sequentialTarget base i)) := by
  apply code.linear _ next
  have read := readRAM (offset := 0#64) known (BitVec.add_zero _) unmasked grant profile
    (Or.inl rfl) (fun impossible => by omega)
  have effect := execute_load_value _ _ _ _ 0 true _ (by decide) write read
  cases which <;> exact effect

theorem wordStoreFetched {mapping : LinuxMapping} {base address physical : Address}
    {s : Machine} {word : BitVec 64} (code : CodeAt mapping base 26 s)
    (dest : (rX_bits (.Regidx 13)).run (staged base 26 s) = .ok address (staged base 26 s))
    (source : (rX_bits (.Regidx 28)).run (staged base 26 s) = .ok word (staged base 26 s))
    (grant : OrdinaryWordWrite (staged base 26 s) address physical) (aligned : address.toNat % 8 = 0) :
    Fetched base 26 s (put (patchWord (staged base 26 s) physical word) .PC (sequentialTarget base 26)) := by
  apply code.linear
  · exact execute_store_value _ _ (.Regidx 13) (.Regidx 28) 0 word source
      (wordStoreRAM word grant aligned dest)
  · exact read_put _ _ _

end Libp2p.ByteEquality.RISCV64
