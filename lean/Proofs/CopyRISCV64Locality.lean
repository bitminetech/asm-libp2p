import Proofs.CopyRISCV64TraceBounds
import Proofs.VarintLengthRISCV64Concurrency

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchByte patchWord)

abbrev Peer := Address × BitVec 8

structure PeerSafe (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (peer : Address) : Prop where
  ordinary : p.ordinary peer
  code : ∀ a, (⟨base, executableExtent⟩ : Region).Contains a → p.physical a ≠ peer
  readable : ∀ r ∈ inputs, ∀ a, r.Contains a → p.physical a ≠ peer
  writable : ∀ a, output.Contains a → p.physical a ≠ peer

theorem Stable.peer {p : Placement} {s t : Machine} (stable : Stable p s t)
    (peer : Peer) (ordinary : p.ordinary peer.1) : Stable p s (patchByte t peer.1 peer.2) :=
  ⟨⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩, stable.2.trans (RAMFrame.insert ordinary _)⟩

structure Context (p : Placement) (base : Address) (initial state : Machine) : Prop where
  stable : Stable p initial state
  image : ImageMapped (p.view state) base
  valid : (⟨base, executableExtent⟩ : Region).Valid
  even : base.toNat % 2 = 0

theorem Frame.context {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s) :
    Context p base s t :=
  ⟨frame.stable, frame.image_preserved boundary code.image, code.valid, code.even⟩

theorem Context.peer {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region}
    (context : Context p base s t) (peer : Peer) (safe : PeerSafe p base inputs output peer.1) :
    Context p base s (patchByte t peer.1 peer.2) := by
  refine ⟨context.stable.peer peer safe.ordinary, ?_, context.valid, context.even⟩
  intro i index
  have inside : (⟨base, executableExtent⟩ : Region).Contains (base + BitVec.ofNat 64 i) := by
    apply Libp2p.VarintLength.RISCV64.region_contains_offset _ context.valid _
    have imageSize : RISCV64.image.length = 150 := by decide +kernel
    rw [imageSize] at index
    exact Nat.lt_trans index (show 150 < executableExtent by decide)
  exact (Libp2p.VarintLength.RISCV64.view_patch_peer p t peer.1 _ peer.2 (safe.code _ inside)).trans
    (context.image i index)

theorem Context.codeAt {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region}
    (context : Context p base s t) (boundary : Boundary p s base inputs output)
    {i : Index} (pc : t.regs.get? .PC = some (sitePC base i)) : CodeAt (p.view t) base i t := by
  have bounds := (site_bounds (siteMember i)).1
  have word : Span ⟨base, executableExtent⟩ (sitePC base i) 4 := site_exec_footprint context.valid i
  have lower : Span ⟨base, executableExtent⟩ (sitePC base i) 2 :=
    code_span base context.valid _ 2 (by omega)
  have upper : Span ⟨base, executableExtent⟩ (sitePC base i + 2#64) 2 := by
    change Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [advanceAddress]
    exact code_span base context.valid _ 2 (by omega)
  obtain ⟨compressed, landing⟩ := boundary.profile t context.stable
  exact ⟨context.image, context.even, compressed, landing, pc,
    (boundary.fetch t context.stable _ _ (Or.inr rfl) word).ordinary,
    (boundary.fetch t context.stable _ _ (Or.inl rfl) lower).ordinary,
    (boundary.fetch t context.stable _ _ (Or.inl rfl) upper).ordinary⟩

theorem Context.read {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} {width : Nat} {i : Index}
    (context : Context p base s t) (boundary : Boundary p s base inputs output)
    (widthOK : width = 1 ∨ width = 8) (readable : ∃ r ∈ inputs, Span r address width)
    (aligned : width = 8 → address.toNat % 8 = 0) :
    PayloadRead (p.view t) (staged base i t) address width := by
  have stable := context.stable.put .nextPC (sequentialTarget base i) rfl
  have native := boundary.read _ stable address width widthOK readable aligned
  exact ⟨boundary.readUnmasked _ stable address width readable, native.ordinary,
    boundary.dataProfile _ stable, aligned⟩

theorem PeerSafe.mappedRead {p : Placement} {base address : Address} {inputs : List Region}
    {output : Region} {s : Machine} {peer : Peer} {width : Nat}
    (safe : PeerSafe p base inputs output peer.1)
    (span : ∃ r ∈ inputs, Span r address width) :
    mappedBytes (p.view (patchByte s peer.1 peer.2)) address width = mappedBytes (p.view s) address width := by
  obtain ⟨r, registered, readable⟩ := span
  exact Libp2p.VarintLength.RISCV64.mappedBytes_patch_peer p s peer.1 address peer.2 width
    (fun i hi => safe.readable r registered _ (readable i hi))

theorem PeerSafe.wordWrite {p : Placement} {base dst : Address} {inputs : List Region} {output : Region}
    {s t : Machine} {peer : Peer} (safe : PeerSafe p base inputs output peer.1)
    (boundary : Boundary p s base inputs output) (value : Word)
    (span : Span output dst 8) :
    patchWord (patchByte t peer.1 peer.2) (p.physical dst) value =
      patchByte (patchWord t (p.physical dst) value) peer.1 peer.2 := by
  apply Libp2p.VarintLength.RISCV64.patchWord_commute_peer
  intro i valid
  rw [← boundary.contiguousOutput dst span i valid]
  exact (safe.writable _ (span i valid)).symm

theorem PeerSafe.byteWrite {p : Placement} {base dst : Address} {inputs : List Region} {output : Region}
    {t : Machine} {peer : Peer} (safe : PeerSafe p base inputs output peer.1) (value : BitVec 8)
    (inside : output.Contains dst) :
    patchByte (patchByte t peer.1 peer.2) (p.physical dst) value =
      patchByte (patchByte t (p.physical dst) value) peer.1 peer.2 :=
  Libp2p.VarintLength.RISCV64.patchByte_commute t _ _ _ _ (safe.writable dst inside).symm

end Libp2p.Copy.RISCV64
