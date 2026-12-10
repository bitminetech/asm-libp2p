import Proofs.YamuxHeaderRISCV64RAM
import Models.RISCV64Placement

namespace Libp2p.YamuxHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Registers touched by this leaf, including the architectural next PC. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x28 | .x29 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨fun r unchanged => (tu.registers r unchanged).trans (st.registers r unchanged),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices⟩

theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s :=
  ⟨Kept.refl s, RAMFrame.refl _ _⟩

theorem Stable.put {p : Placement} {s t : Machine} (stable : Stable p s t)
    (r : Register) (value : RegisterType r) (permitted : volatile r = true) :
    Stable p s (put t r value) := by
  refine ⟨stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, stable.2⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [permitted] at unchanged

theorem Stable.patch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (a : Address) (v : BitVec 8) (ordinary : p.ordinary (p.physical a)) :
    Stable p s (patchByte t (p.physical a) v) := by
  exact ⟨stable.1.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    stable.2.trans (p.frame_insert t a v ordinary)⟩

/-- Only physical backing of the output may change. -/
def OutputBacking (p : Placement) (output : Region) (physical : Address) : Prop :=
  ∃ a, output.Contains a ∧ p.physical a = physical

structure Frame (p : Placement) (output : Region) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ physical, ¬OutputBacking p output physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?

theorem Frame.refl (p : Placement) (output : Region) (s : Machine) : Frame p output s s :=
  ⟨Stable.refl p s, fun _ _ => rfl⟩

theorem Frame.put {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (r : Register) (value : RegisterType r)
    (permitted : volatile r = true) : Frame p output s (put t r value) :=
  ⟨frame.stable.put r value permitted, frame.outside⟩

theorem Frame.patch {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (a : Address) (v : BitVec 8)
    (inside : output.Contains a) (ordinary : p.ordinary (p.physical a)) :
    Frame p output s (patchByte t (p.physical a) v) := by
  refine ⟨frame.stable.patch a v ordinary, ?_⟩
  intro physical outside
  have apart : (p.physical a).toNat ≠ physical.toNat := by
    intro eq
    apply outside
    exact ⟨a, inside, BitVec.eq_of_toNat_eq eq⟩
  simpa [patchByte, Std.ExtHashMap.getElem?_insert, apart] using frame.outside physical outside

theorem Frame.view_outside {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (a : Address)
    (apart : ∀ b, output.Contains b → p.physical b ≠ p.physical a) :
    (p.view t).byteAt a = (p.view s).byteAt a := by
  have outside : ¬OutputBacking p output (p.physical a) := by
    rintro ⟨b, inside, eq⟩
    exact apart b inside eq
  change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
  rw [frame.outside _ outside]

/-- OS mapping grants remain valid for any state preserving architectural
    configuration and page-table metadata. This excludes intermediate-state
    assumptions about the value produced by a particular instruction. -/
structure Boundary (p : Placement) (initial : Machine) (base : Address)
    (inputs : List Region) (output : Region) : Prop where
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a, (∃ r ∈ inputs, Span r a 8) →
    a.toNat % 8 = 0 → ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a, (∃ r ∈ inputs, Span r a 8) →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → ∀ a, output.Contains a →
    OrdinaryByteWrite t a (p.physical a)
  ordinaryOutput : ∀ a, output.Contains a → p.ordinary (p.physical a)
  separateCode : ∀ a, output.Contains a → ∀ i, i < image.length →
    p.physical a ≠ p.physical (base + BitVec.ofNat 64 i)
  distinctOutput : ∀ a b, output.Contains a → output.Contains b →
    p.physical a = p.physical b → a = b

theorem Frame.image_preserved {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (loaded : ImageMapped (p.view s) base) :
    ImageMapped (p.view t) base := by
  intro i inside
  rw [frame.view_outside _ (fun b loan => boundary.separateCode b loan i inside)]
  exact loaded i inside

theorem Frame.site_grants {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (index : Fin 25) :
    OrdinaryRead (p.view t) t (sitePC base index) 4 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC base index) 2 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC base index + 2#64) 2 (.InstructionFetch ()) := by
  have member : siteAt index ∈ sites := List.getElem_mem index.isLt
  have bounds := site_bounds member
  have word : Span ⟨base, executableExtent⟩ (sitePC base index) 4 :=
    code_span base valid _ 4 bounds.1
  have lower : Span ⟨base, executableExtent⟩ (sitePC base index) 2 :=
    code_span base valid _ 2 (by omega)
  have upper : Span ⟨base, executableExtent⟩ (sitePC base index + 2#64) 2 := by
    change Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 (siteAt index).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span base valid _ 2 (by omega)
  exact ⟨(boundary.fetch t frame.stable _ 4 (Or.inr rfl) word).ordinary,
    (boundary.fetch t frame.stable _ 2 (Or.inl rfl) lower).ordinary,
    (boundary.fetch t frame.stable _ 2 (Or.inl rfl) upper).ordinary⟩

theorem Frame.prepared {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (base : Address) (index : Fin 25) :
    Frame p output s (Libp2p.YamuxHeader.RISCV64.prepared base index t) :=
  frame.put .nextPC _ rfl

theorem Frame.prepared_write_grant {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (index : Fin 25) (a : Address) (inside : output.Contains a) :
    OrdinaryByteWrite (Libp2p.YamuxHeader.RISCV64.prepared base index t) a (p.physical a) :=
  boundary.write _ (frame.prepared base index).stable a inside

/-- First output store is fetched and executed from the entry boundary; its
    resulting frame continues to protect executable and mapping metadata. -/
theorem Frame.store_zero {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 4))
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 4 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 0#64)) :
    Replay base t [siteAt 4]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 4 t)
        (p.physical (out + 0#64)) 0#8) .PC (sequentialTarget base 4)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 4 t)
        (p.physical (out + 0#64)) 0#8) .PC (sequentialTarget base 4)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 4
  have ram := frame.prepared_write_grant boundary 4 (out + 0#64) inside
  refine ⟨store_from_RAM_4 (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher ram pointer, ?_⟩
  exact ((frame.prepared base 4).patch (out + 0#64) 0#8 inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

end Libp2p.YamuxHeader.RISCV64
