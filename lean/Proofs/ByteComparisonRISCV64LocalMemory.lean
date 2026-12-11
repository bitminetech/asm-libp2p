import Proofs.ByteComparisonRISCV64LocalRegisters

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (applyPeers applyPeers_regs put_peers UserRAM)
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite patchWord)

structure ReadGrant (p : Placement) (s : Machine) (address : Address) : Prop where
  load : ∀ t, Stable p s t → ReadAt (p.view t) t address (p.physical address) 8 (.Load .Data)
  unmasked : ∀ t, Stable p s t → (transform_effective_address (.Virtaddr address) (.Load .Data)).run t =
    .ok (.Virtaddr address) t
  profile : ∀ t, Stable p s t → UserRAM t
  aligned : address.toNat % 8 = 0

structure WriteGrant (p : Placement) (s : Machine) (address : Address) : Prop where
  store : ∀ t, Stable p s t → OrdinaryWordWrite t address (p.physical address)
  aligned : address.toNat % 8 = 0
  contiguous : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) = p.physical address + BitVec.ofNat 64 i

set_option Elab.async false
set_option maxRecDepth 4000
theorem Context.localLoad {p : Placement} {base pointer address : Address}
    {writes regions : List Region} {r : Region} {s t : Machine}
    {i : Index} {offset : BitVec 12} {src dst : regidx} {reg : Register}
    (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i)) (which : LoadSite i src offset dst)
    (registered : r ∈ regions) (span : Span r address 8) (grant : ReadGrant p s address)
    (effective : pointer + sign_extend (m := 64) offset = address)
    (read : ∀ u, u.regs = t.regs → (rX_bits src).run (staged base i u) = .ok pointer (staged base i u))
    (castValue : Address → RegisterType reg) (value : Address) (decoded : extend_value false (mappedBytes (p.view t) address 8) = value)
    (write : ∀ u, (wX_bits dst value).run u = .ok () (put u reg (castValue value)))
    (other : (.nextPC : Register) ≠ reg) :
    LocalAt p base regions i t (put (put (staged base i t) reg (castValue value)) .PC
      (sequentialTarget base i)) := by
  have run {u : Machine} (current : Context p base s u) (same : u.regs = t.regs)
      (known : extend_value false (mappedBytes (p.view u) address 8) = value) :
      Fetched base i u (put (put (staged base i u) reg (castValue value)) .PC (sequentialTarget base i)) := by
    have code := current.codeAt boundary (by rwa [same])
    have stage := current.stable.stage base i
    have mapped : p.view (staged base i u) = p.view u := rfl
    have source := (grant.load _ stage).ordinary
    rw [mapped] at source
    have commit : (wX_bits dst (extend_value false (mappedBytes (p.view u) address 8))).run
        (staged base i u) = .ok () (put (staged base i u) reg (castValue value)) := by
      rw [known]
      exact write _
    exact loadFetched code which (read u same) effective (grant.unmasked _ stage)
      source (grant.profile _ stage) grant.aligned commit
      ((read_put_other _ reg .nextPC _ other).trans (read_put _ _ _))
  refine ⟨run ctx rfl decoded, ?_⟩
  intro peers safe
  have moved := run (ctx.peers peers safe) (applyPeers_regs t peers)
    ((congrArg (extend_value false) (safe.load registered span)).trans decoded)
  simpa only [staged, put_peers] using moved

theorem Context.localStore {p : Placement} {base pointer address word : Address}
    {writes regions : List Region} {r : Region} {s t : Machine}
    {i : Index} {offset : BitVec 12} {src dst : regidx}
    (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i)) (which : StoreSite i dst src offset)
    (registered : r ∈ regions) (span : Span r address 8) (grant : WriteGrant p s address)
    (effective : pointer + sign_extend (m := 64) offset = address)
    (readDest : ∀ u, u.regs = t.regs → (rX_bits dst).run (staged base i u) = .ok pointer (staged base i u))
    (readSrc : ∀ u, u.regs = t.regs → (rX_bits src).run (staged base i u) = .ok word (staged base i u)) :
    LocalAt p base regions i t (put (patchWord (staged base i t) (p.physical address) word) .PC
      (sequentialTarget base i)) := by
  have run {u : Machine} (current : Context p base s u) (same : u.regs = t.regs) :
      Fetched base i u (put (patchWord (staged base i u) (p.physical address) word) .PC
        (sequentialTarget base i)) :=
    storeFetched (current.codeAt boundary (by rwa [same])) which (readDest u same) (readSrc u same)
      effective (grant.store _ (current.stable.stage base i)) grant.aligned
  refine ⟨run ctx rfl, ?_⟩
  intro peers safe
  have moved := run (ctx.peers peers safe) (applyPeers_regs t peers)
  have same : staged base i (applyPeers t peers) = applyPeers (staged base i t) peers :=
    put_peers t .nextPC _ peers
  rw [same, safe.store registered span grant.contiguous word] at moved
  simpa only [put_peers] using moved

end Libp2p.ByteComparison.RISCV64
