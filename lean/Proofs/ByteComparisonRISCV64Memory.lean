import Proofs.ByteComparisonRISCV64Fetch
import Proofs.ZeroRISCV64Memory

namespace Libp2p.ByteComparison.RISCV64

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

inductive LoadSite : Index → regidx → BitVec 12 → regidx → Prop where
  | leftLength : LoadSite 2 (.Regidx 10) 32 (.Regidx 5)
  | rightLength : LoadSite 3 (.Regidx 10) 40 (.Regidx 6)
  | leftExtent : LoadSite 5 (.Regidx 10) 0 (.Regidx 7)
  | leftOffset : LoadSite 6 (.Regidx 10) 8 (.Regidx 28)
  | rightExtent : LoadSite 10 (.Regidx 10) 16 (.Regidx 7)
  | rightOffset : LoadSite 11 (.Regidx 10) 24 (.Regidx 28)
  | savedLink : LoadSite 21 (.Regidx 2) 8 (.Regidx 1)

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
    {s updated : Machine} {i : Index} {offset : BitVec 12} {src dst : regidx}
    (code : CodeAt mapping base i s) (which : LoadSite i src offset dst)
    (known : (rX_bits src).run (staged base i s) = .ok job (staged base i s))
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

inductive StoreSite : Index → regidx → regidx → BitVec 12 → Prop where
  | saveLink : StoreSite 1 (.Regidx 2) (.Regidx 1) 8
  | mismatch : StoreSite 15 (.Regidx 13) (.Regidx 0) 0

theorem storeEffect {i : Index} {base src : regidx} {offset : BitVec 12}
    (which : StoreSite i base src offset) {s after : Machine} {word : BitVec 64}
    (read : (rX_bits src).run s = .ok word s)
    (write : (vmem_write base (sign_extend (m := 64) offset) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) after := by
  cases which <;> exact execute_store_value s after _ _ _ word read write

private theorem wordStoreAt {s : Machine} {address physical pointer : Address} {ptr : regidx} (word offset : BitVec 64)
    (grant : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (known : (rX_bits ptr).run s = .ok pointer s) (effective : pointer + offset = address) :
    (vmem_write ptr offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have source : (get_transformed_data_addr ptr offset (.Store .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure,
      known, effective, grant.unmasked]
  have written := Libp2p.VarintPut.RISCV64.virtualWordWrite grant aligned word
  simp only [EStateM.run] at source written
  simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, written]

theorem storeFetched {mapping : LinuxMapping} {base address physical pointer : Address}
    {s : Machine} {i : Index} {dst src : regidx} {offset : BitVec 12} {word : BitVec 64}
    (code : CodeAt mapping base i s) (which : StoreSite i dst src offset)
    (dest : (rX_bits dst).run (staged base i s) = .ok pointer (staged base i s))
    (source : (rX_bits src).run (staged base i s) = .ok word (staged base i s))
    (effective : pointer + sign_extend (m := 64) offset = address)
    (grant : OrdinaryWordWrite (staged base i s) address physical) (aligned : address.toNat % 8 = 0) :
    Fetched base i s (put (patchWord (staged base i s) physical word) .PC
      (sequentialTarget base i)) := by
  apply code.linear
  · exact storeEffect which source (wordStoreAt word _ grant aligned dest effective)
  · exact read_put _ _ _

end Libp2p.ByteComparison.RISCV64
