import Proofs.ByteComparisonRISCV64Frame

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Boundary (p : Placement) (initial : Machine) (base : Address)
    (writes : List Region) : Prop where
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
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

theorem Frame.site_grants {p : Placement} {s t : Machine} {base : Address}
    {writes : List Region} (boundary : Boundary p s base writes)
    (frame : Frame p writes s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (index : Index) :
    OrdinaryRead (p.view t) t (sitePC base index) 4 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC base index) 2 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC base index + 2#64) 2 (.InstructionFetch ()) := by
  have member : siteAt index ∈ sites := siteMember index
  have bounds := site_bounds member
  have word : Span ⟨base, executableExtent⟩ (sitePC base index) 4 :=
    code_span base valid _ 4 bounds.1
  have lower : Span ⟨base, executableExtent⟩ (sitePC base index) 2 :=
    code_span base valid _ 2 (by omega)
  have upper : Span ⟨base, executableExtent⟩ (sitePC base index + 2#64) 2 := by
    change Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 (siteAt index).offset + BitVec.ofNat 64 2) 2
    rw [Libp2p.VarintLength.RISCV64.address_offset]
    exact code_span base valid _ 2 (by omega)
  exact ⟨(boundary.fetch t frame.stable _ 4 (Or.inr rfl) word).ordinary,
    (boundary.fetch t frame.stable _ 2 (Or.inl rfl) lower).ordinary,
    (boundary.fetch t frame.stable _ 2 (Or.inl rfl) upper).ordinary⟩

theorem Frame.codeAt {p : Placement} {s t : Machine} {base : Address}
    {writes : List Region} (boundary : Boundary p s base writes)
    (frame : Frame p writes s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    {i : Index} (pc : t.regs.get? .PC = some (sitePC base i)) : CodeAt (p.view t) base i t := by
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid i
  obtain ⟨compressed, landing⟩ := boundary.profile _ frame.stable
  exact ⟨frame.image_preserved boundary loaded, even, compressed, landing, pc, word, lower, higher⟩

theorem Frame.stage {p : Placement} {writes : List Region} {s t : Machine}
    (frame : Frame p writes s t) (base : Address) (i : Index) : Frame p writes s (staged base i t) :=
  frame.trans (Frame.putLocal p writes t .nextPC rfl _)


theorem sitePC_even {base : Address} (even : base.toNat % 2 = 0) (i : Index) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 :=
  Libp2p.VarintLength.RISCV64.aligned_offset base even _ (site_bounds (siteMember i)).2.1

end Libp2p.ByteComparison.RISCV64
