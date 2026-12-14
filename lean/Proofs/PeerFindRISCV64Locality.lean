import Proofs.PeerFindRISCV64Frame

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open VarintLength.RISCV64 (DecodeProfile patchByte patchWord)

structure Boundary (p : Placement) (initial : Machine) (base : Address)
    (writes : List Region) : Prop where
  profile : ∀ t, Stable p initial t → DecodeProfile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  separateCode : ∀ r ∈ writes, ∀ a, r.Contains a → ∀ i, i < image.length →
    p.physical a ≠ p.physical (base + BitVec.ofNat 64 i)

theorem Frame.image_preserved {p : Placement} {s t : Machine} {base : Address}
    {writes : List Region} (boundary : Boundary p s base writes)
    (frame : Frame p writes s t) (loaded : ImageMapped (p.view s) base) :
    ImageMapped (p.view t) base := by
  intro i inside
  rw [frame.view_outside _ (fun r member b loan => boundary.separateCode r member b loan i inside)]
  exact loaded i inside

theorem siteMember (i : Index) : siteAt i ∈ sites := List.getElem_mem i.isLt

theorem sitePC_even {base : Address} (even : base.toNat % 2 = 0) (i : Index) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 :=
  Libp2p.VarintLength.RISCV64.aligned_offset base even _ (site_bounds (siteMember i)).2.1

structure PeerSafe (p : Placement) (base : Address) (regions : List Region) (a : Address) : Prop where
  ordinary : p.ordinary a
  wrapperCode : ∀ x, (⟨base, executableExtent⟩ : Region).Contains x → p.physical x ≠ a
  nested : ByteComparison.RISCV64.PeerSafe p (compareAt base) regions a
  data : ∀ r ∈ regions, ∀ x, r.Contains x → p.physical x ≠ a

def SafeBatch (p : Placement) (base : Address) (regions : List Region) (peers : List Peer) : Prop :=
  ∀ peer ∈ peers, PeerSafe p base regions peer.1

structure Context (p : Placement) (base : Address) (initial state : Machine) : Prop where
  stable : Stable p initial state
  image : ImageMapped (p.view state) base
  valid : (⟨base, executableExtent⟩ : Region).Valid
  even : base.toNat % 2 = 0

theorem Frame.context {p : Placement} {base : Address} {writes : List Region} {s t : Machine}
    (frame : Frame p writes s t) (boundary : Boundary p s base writes)
    (image : ImageMapped (p.view s) base) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (even : base.toNat % 2 = 0) : Context p base s t :=
  ⟨frame.stable, frame.image_preserved boundary image, valid, even⟩

theorem Stable.peer {p : Placement} {s t : Machine} (stable : Stable p s t)
    (peer : Peer) (ordinary : p.ordinary peer.1) : Stable p s (patchByte t peer.1 peer.2) :=
  ⟨stable.registers, stable.ram.trans (RAMFrame.insert ordinary _),
    stable.tags, stable.effects, stable.cycles, stable.choices⟩

theorem Context.peer {p : Placement} {base : Address} {regions : List Region} {s t : Machine}
    (ctx : Context p base s t) (peer : Peer) (safe : PeerSafe p base regions peer.1) :
    Context p base s (patchByte t peer.1 peer.2) := by
  refine ⟨ctx.stable.peer peer safe.ordinary, ?_, ctx.valid, ctx.even⟩
  intro i hi
  have inside : (⟨base, executableExtent⟩ : Region).Contains (base + BitVec.ofNat 64 i) := by
    apply Libp2p.VarintLength.RISCV64.region_contains_offset _ ctx.valid _
    have imageSize : RISCV64.image.length = 160 := image_length
    rw [imageSize] at hi
    exact Nat.lt_trans hi (show 160 < executableExtent by decide)
  exact (Libp2p.VarintLength.RISCV64.view_patch_peer p t peer.1 _ peer.2
    (safe.wrapperCode _ inside)).trans (ctx.image i hi)

theorem Context.peers {p : Placement} {base : Address} {regions : List Region} {s t : Machine}
    (ctx : Context p base s t) (peers : List Peer) (safe : SafeBatch p base regions peers) :
    Context p base s (applyPeers t peers) := by
  induction peers generalizing t with
  | nil => exact ctx
  | cons w rest ih =>
    exact ih (ctx.peer w (safe w (by simp))) (fun q hq => safe q (by simp [hq]))

theorem Context.codeAt {p : Placement} {s t : Machine} {base : Address}
    {writes : List Region} (ctx : Context p base s t) (boundary : Boundary p s base writes)
    {i : Index} (pc : t.regs.get? .PC = some (sitePC base i)) : FetchContext (p.view t) t base i := by
  have bounds := (site_bounds (siteMember i)).1
  have word : Span ⟨base, executableExtent⟩ (sitePC base i) 4 := code_span base ctx.valid _ 4 bounds
  have lower : Span ⟨base, executableExtent⟩ (sitePC base i) 2 :=
    code_span base ctx.valid _ 2 (by omega)
  have upper : Span ⟨base, executableExtent⟩ (sitePC base i + 2#64) 2 := by
    change Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [Libp2p.VarintLength.RISCV64.address_offset]
    exact code_span base ctx.valid _ 2 (by omega)
  exact ⟨ctx.image, ctx.even, boundary.profile t ctx.stable, pc,
    (boundary.fetch t ctx.stable _ _ (Or.inr rfl) word).ordinary,
    (boundary.fetch t ctx.stable _ _ (Or.inl rfl) lower).ordinary,
    (boundary.fetch t ctx.stable _ _ (Or.inl rfl) upper).ordinary⟩

theorem SafeBatch.load {p : Placement} {base address : Address} {regions : List Region}
    {s : Machine} {peers : List Peer} {r : Region} {n : Nat}
    (safe : SafeBatch p base regions peers) (registered : r ∈ regions) (readable : Span r address n) :
    mappedBytes (p.view (applyPeers s peers)) address n = mappedBytes (p.view s) address n :=
  Libp2p.VarintLength.RISCV64.mappedBytes_peers p s address n peers
    (fun peer hp i hi => (safe peer hp).data r registered _ (readable i hi))

theorem SafeBatch.store {p : Placement} {base address : Address} {regions : List Region}
    {s : Machine} {peers : List Peer} {r : Region}
    (safe : SafeBatch p base regions peers) (registered : r ∈ regions) (writable : Span r address 8)
    (contiguous : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) = p.physical address + BitVec.ofNat 64 i)
    (word : Address) :
    patchWord (applyPeers s peers) (p.physical address) word =
      applyPeers (patchWord s (p.physical address) word) peers := by
  apply Libp2p.VarintLength.RISCV64.patchWord_commute_peers
  intro peer hp i hi
  rw [← contiguous i hi]
  exact ((safe peer hp).data r registered _ (writable i hi)).symm

structure LocalAt (p : Placement) (base : Address) (regions : List Region) (i : Index)
    (s t : Machine) : Prop where
  fetched : fetchedStep base i s t
  replay : ∀ peers, SafeBatch p base regions peers →
    fetchedStep base i (applyPeers s peers) (applyPeers t peers)


theorem Context.localRegisters {p : Placement} {base : Address} {writes regions : List Region}
    {s t : Machine} {i : Index} (ctx : Context p base s t) (boundary : Boundary p s base writes)
    (pc : t.regs.get? .PC = some (sitePC base i)) (transition : Machine → Machine)
    (commute : ∀ state peers, transition (applyPeers state peers) = applyPeers (transition state) peers)
    (step : ∀ u, u.regs = t.regs → Stable p s u → FetchContext (p.view u) u base i →
      fetchedStep base i u (transition u)) :
    LocalAt p base regions i t (transition t) := by
  refine ⟨step t rfl ctx.stable (ctx.codeAt boundary pc), ?_⟩
  intro peers safe
  have moved := ctx.peers peers safe
  have same := applyPeers_regs t peers
  rw [← commute]
  exact step _ same moved.stable (moved.codeAt boundary (by rwa [same]))

#print axioms Context.localRegisters

end Libp2p.PeerFind.RISCV64
