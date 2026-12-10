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

theorem Frame.store_5 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 5))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 5 t).regs.get? .x5 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 5 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 1#64)) :
    Replay base t [siteAt 5]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 5 t)
        (p.physical (out + 1#64)) (value.truncate 8)) .PC (sequentialTarget base 5)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 5 t)
        (p.physical (out + 1#64)) (value.truncate 8)) .PC (sequentialTarget base 5)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 5
  have ram := frame.prepared_write_grant boundary 5 (out + 1#64) inside
  refine ⟨store_from_RAM_5 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 5).patch (out + 1#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_7 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 7))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 7 t).regs.get? .x29 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 7 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 2#64)) :
    Replay base t [siteAt 7]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 7 t)
        (p.physical (out + 2#64)) (value.truncate 8)) .PC (sequentialTarget base 7)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 7 t)
        (p.physical (out + 2#64)) (value.truncate 8)) .PC (sequentialTarget base 7)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 7
  have ram := frame.prepared_write_grant boundary 7 (out + 2#64) inside
  refine ⟨store_from_RAM_7 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 7).patch (out + 2#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_8 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 8))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 8 t).regs.get? .x6 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 8 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 3#64)) :
    Replay base t [siteAt 8]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 8 t)
        (p.physical (out + 3#64)) (value.truncate 8)) .PC (sequentialTarget base 8)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 8 t)
        (p.physical (out + 3#64)) (value.truncate 8)) .PC (sequentialTarget base 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 8
  have ram := frame.prepared_write_grant boundary 8 (out + 3#64) inside
  refine ⟨store_from_RAM_8 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 8).patch (out + 3#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_10 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 10))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 10 t).regs.get? .x29 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 10 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 4#64)) :
    Replay base t [siteAt 10]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 10 t)
        (p.physical (out + 4#64)) (value.truncate 8)) .PC (sequentialTarget base 10)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 10 t)
        (p.physical (out + 4#64)) (value.truncate 8)) .PC (sequentialTarget base 10)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 10
  have ram := frame.prepared_write_grant boundary 10 (out + 4#64) inside
  refine ⟨store_from_RAM_10 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 10).patch (out + 4#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_12 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 12))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 12 t).regs.get? .x29 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 12 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 5#64)) :
    Replay base t [siteAt 12]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 12 t)
        (p.physical (out + 5#64)) (value.truncate 8)) .PC (sequentialTarget base 12)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 12 t)
        (p.physical (out + 5#64)) (value.truncate 8)) .PC (sequentialTarget base 12)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 12
  have ram := frame.prepared_write_grant boundary 12 (out + 5#64) inside
  refine ⟨store_from_RAM_12 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 12).patch (out + 5#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_14 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 14))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 14 t).regs.get? .x29 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 14 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 6#64)) :
    Replay base t [siteAt 14]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 14 t)
        (p.physical (out + 6#64)) (value.truncate 8)) .PC (sequentialTarget base 14)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 14 t)
        (p.physical (out + 6#64)) (value.truncate 8)) .PC (sequentialTarget base 14)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 14
  have ram := frame.prepared_write_grant boundary 14 (out + 6#64) inside
  refine ⟨store_from_RAM_14 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 14).patch (out + 6#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_15 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 15))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 15 t).regs.get? .x7 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 15 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 7#64)) :
    Replay base t [siteAt 15]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 15 t)
        (p.physical (out + 7#64)) (value.truncate 8)) .PC (sequentialTarget base 15)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 15 t)
        (p.physical (out + 7#64)) (value.truncate 8)) .PC (sequentialTarget base 15)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 15
  have ram := frame.prepared_write_grant boundary 15 (out + 7#64) inside
  refine ⟨store_from_RAM_15 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 15).patch (out + 7#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_17 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 17))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 17 t).regs.get? .x29 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 17 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 8#64)) :
    Replay base t [siteAt 17]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 17 t)
        (p.physical (out + 8#64)) (value.truncate 8)) .PC (sequentialTarget base 17)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 17 t)
        (p.physical (out + 8#64)) (value.truncate 8)) .PC (sequentialTarget base 17)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 17
  have ram := frame.prepared_write_grant boundary 17 (out + 8#64) inside
  refine ⟨store_from_RAM_17 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 17).patch (out + 8#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_19 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 19))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 19 t).regs.get? .x29 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 19 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 9#64)) :
    Replay base t [siteAt 19]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 19 t)
        (p.physical (out + 9#64)) (value.truncate 8)) .PC (sequentialTarget base 19)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 19 t)
        (p.physical (out + 9#64)) (value.truncate 8)) .PC (sequentialTarget base 19)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 19
  have ram := frame.prepared_write_grant boundary 19 (out + 9#64) inside
  refine ⟨store_from_RAM_19 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 19).patch (out + 9#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_21 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 21))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 21 t).regs.get? .x29 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 21 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 10#64)) :
    Replay base t [siteAt 21]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 21 t)
        (p.physical (out + 10#64)) (value.truncate 8)) .PC (sequentialTarget base 21)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 21 t)
        (p.physical (out + 10#64)) (value.truncate 8)) .PC (sequentialTarget base 21)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 21
  have ram := frame.prepared_write_grant boundary 21 (out + 10#64) inside
  refine ⟨store_from_RAM_21 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 21).patch (out + 10#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.store_22 {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 22))
    (known : (Libp2p.YamuxHeader.RISCV64.prepared base 22 t).regs.get? .x28 = some value)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 22 t).regs.get? .x14 = some out)
    (inside : output.Contains (out + 11#64)) :
    Replay base t [siteAt 22]
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 22 t)
        (p.physical (out + 11#64)) (value.truncate 8)) .PC (sequentialTarget base 22)) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put (patchByte (Libp2p.YamuxHeader.RISCV64.prepared base 22 t)
        (p.physical (out + 11#64)) (value.truncate 8)) .PC (sequentialTarget base 22)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 22
  have ram := frame.prepared_write_grant boundary 22 (out + 11#64) inside
  refine ⟨store_from_RAM_22 value (frame.image_preserved boundary loaded) even comp landing pc
    word lower higher known ram pointer, ?_⟩
  exact ((frame.prepared base 22).patch (out + 11#64) (value.truncate 8) inside
    (boundary.ordinaryOutput _ inside)).put .PC _ rfl

theorem Frame.shift_6 {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 6)) (known : t.regs.get? .x6 = some value) :
    Replay base t [siteAt 6] (writeAdvanced base 6 t .x29 (value >>> 8)) ∧
    Frame p output s (writeAdvanced base 6 t .x29 (value >>> 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 6
  refine ⟨shift_fetched_6 value (frame.image_preserved boundary loaded) even comp landing pc known
    word lower higher, ?_⟩
  exact (((frame.prepared base 6).put .x29 _ rfl).put .PC _ rfl)

theorem Frame.shift_9 {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 9)) (known : t.regs.get? .x7 = some value) :
    Replay base t [siteAt 9] (writeAdvanced base 9 t .x29 (value >>> 24)) ∧
    Frame p output s (writeAdvanced base 9 t .x29 (value >>> 24)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 9
  refine ⟨shift_fetched_9 value (frame.image_preserved boundary loaded) even comp landing pc known
    word lower higher, ?_⟩
  exact (((frame.prepared base 9).put .x29 _ rfl).put .PC _ rfl)

theorem Frame.shift_11 {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 11)) (known : t.regs.get? .x7 = some value) :
    Replay base t [siteAt 11] (writeAdvanced base 11 t .x29 (value >>> 16)) ∧
    Frame p output s (writeAdvanced base 11 t .x29 (value >>> 16)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 11
  refine ⟨shift_fetched_11 value (frame.image_preserved boundary loaded) even comp landing pc known
    word lower higher, ?_⟩
  exact (((frame.prepared base 11).put .x29 _ rfl).put .PC _ rfl)

theorem Frame.shift_13 {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 13)) (known : t.regs.get? .x7 = some value) :
    Replay base t [siteAt 13] (writeAdvanced base 13 t .x29 (value >>> 8)) ∧
    Frame p output s (writeAdvanced base 13 t .x29 (value >>> 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 13
  refine ⟨shift_fetched_13 value (frame.image_preserved boundary loaded) even comp landing pc known
    word lower higher, ?_⟩
  exact (((frame.prepared base 13).put .x29 _ rfl).put .PC _ rfl)

theorem Frame.shift_16 {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 16)) (known : t.regs.get? .x28 = some value) :
    Replay base t [siteAt 16] (writeAdvanced base 16 t .x29 (value >>> 24)) ∧
    Frame p output s (writeAdvanced base 16 t .x29 (value >>> 24)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 16
  refine ⟨shift_fetched_16 value (frame.image_preserved boundary loaded) even comp landing pc known
    word lower higher, ?_⟩
  exact (((frame.prepared base 16).put .x29 _ rfl).put .PC _ rfl)

theorem Frame.shift_18 {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 18)) (known : t.regs.get? .x28 = some value) :
    Replay base t [siteAt 18] (writeAdvanced base 18 t .x29 (value >>> 16)) ∧
    Frame p output s (writeAdvanced base 18 t .x29 (value >>> 16)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 18
  refine ⟨shift_fetched_18 value (frame.image_preserved boundary loaded) even comp landing pc known
    word lower higher, ?_⟩
  exact (((frame.prepared base 18).put .x29 _ rfl).put .PC _ rfl)

theorem Frame.shift_20 {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 20)) (known : t.regs.get? .x28 = some value) :
    Replay base t [siteAt 20] (writeAdvanced base 20 t .x29 (value >>> 8)) ∧
    Frame p output s (writeAdvanced base 20 t .x29 (value >>> 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 20
  refine ⟨shift_fetched_20 value (frame.image_preserved boundary loaded) even comp landing pc known
    word lower higher, ?_⟩
  exact (((frame.prepared base 20).put .x29 _ rfl).put .PC _ rfl)

theorem Frame.zero {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 23)) :
    Replay base t [siteAt 23] (writeAdvanced base 23 t .x10 0#64) ∧
    Frame p output s (writeAdvanced base 23 t .x10 0#64) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 23
  refine ⟨zero_fetched (frame.image_preserved boundary loaded) even comp landing pc word lower higher, ?_⟩
  exact (((frame.prepared base 23).put .x10 _ rfl).put .PC _ rfl)

theorem Frame.load_0 {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 0)) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 0 t).regs.get? .x10 = some address) :
    Replay base t [siteAt 0] (writeAdvanced base 0 t .x5 (mappedBytes (p.view t) address 8)) ∧
    Frame p output s (writeAdvanced base 0 t .x5 (mappedBytes (p.view t) address 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 0
  have stable := (frame.prepared base 0).stable
  obtain ⟨status, mode, atStatus, mp, user, translateMode⟩ := boundary.dataProfile _ stable
  have read := (boundary.read _ stable address loan aligned).ordinary
  change OrdinaryRead (p.view t) (Libp2p.YamuxHeader.RISCV64.prepared base 0 t)
    address 8 (.Load .Data) at read
  have unmasked := boundary.readUnmasked _ stable address loan
  refine ⟨load_from_RAM_0 (frame.image_preserved boundary loaded) even comp landing pc word lower higher
    status mode atStatus mp user translateMode read aligned pointer unmasked, ?_⟩
  exact (((frame.prepared base 0).put .x5 _ rfl).put .PC _ rfl)

theorem Frame.load_1 {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 1)) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 1 t).regs.get? .x11 = some address) :
    Replay base t [siteAt 1] (writeAdvanced base 1 t .x6 (mappedBytes (p.view t) address 8)) ∧
    Frame p output s (writeAdvanced base 1 t .x6 (mappedBytes (p.view t) address 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 1
  have stable := (frame.prepared base 1).stable
  obtain ⟨status, mode, atStatus, mp, user, translateMode⟩ := boundary.dataProfile _ stable
  have read := (boundary.read _ stable address loan aligned).ordinary
  change OrdinaryRead (p.view t) (Libp2p.YamuxHeader.RISCV64.prepared base 1 t)
    address 8 (.Load .Data) at read
  have unmasked := boundary.readUnmasked _ stable address loan
  refine ⟨load_from_RAM_1 (frame.image_preserved boundary loaded) even comp landing pc word lower higher
    status mode atStatus mp user translateMode read aligned pointer unmasked, ?_⟩
  exact (((frame.prepared base 1).put .x6 _ rfl).put .PC _ rfl)

theorem Frame.load_2 {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 2)) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 2 t).regs.get? .x12 = some address) :
    Replay base t [siteAt 2] (writeAdvanced base 2 t .x7 (mappedBytes (p.view t) address 8)) ∧
    Frame p output s (writeAdvanced base 2 t .x7 (mappedBytes (p.view t) address 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 2
  have stable := (frame.prepared base 2).stable
  obtain ⟨status, mode, atStatus, mp, user, translateMode⟩ := boundary.dataProfile _ stable
  have read := (boundary.read _ stable address loan aligned).ordinary
  change OrdinaryRead (p.view t) (Libp2p.YamuxHeader.RISCV64.prepared base 2 t)
    address 8 (.Load .Data) at read
  have unmasked := boundary.readUnmasked _ stable address loan
  refine ⟨load_from_RAM_2 (frame.image_preserved boundary loaded) even comp landing pc word lower higher
    status mode atStatus mp user translateMode read aligned pointer unmasked, ?_⟩
  exact (((frame.prepared base 2).put .x7 _ rfl).put .PC _ rfl)

theorem Frame.load_3 {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 3)) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8)
    (pointer : (Libp2p.YamuxHeader.RISCV64.prepared base 3 t).regs.get? .x13 = some address) :
    Replay base t [siteAt 3] (writeAdvanced base 3 t .x28 (mappedBytes (p.view t) address 8)) ∧
    Frame p output s (writeAdvanced base 3 t .x28 (mappedBytes (p.view t) address 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 3
  have stable := (frame.prepared base 3).stable
  obtain ⟨status, mode, atStatus, mp, user, translateMode⟩ := boundary.dataProfile _ stable
  have read := (boundary.read _ stable address loan aligned).ordinary
  change OrdinaryRead (p.view t) (Libp2p.YamuxHeader.RISCV64.prepared base 3 t)
    address 8 (.Load .Data) at read
  have unmasked := boundary.readUnmasked _ stable address loan
  refine ⟨load_from_RAM_3 (frame.image_preserved boundary loaded) even comp landing pc word lower higher
    status mode atStatus mp user translateMode read aligned pointer unmasked, ?_⟩
  exact (((frame.prepared base 3).put .x28 _ rfl).put .PC _ rfl)

theorem Frame.return_ {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (target : Address)
    (pc : t.regs.get? .PC = some (sitePC base 24)) (link : t.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    Replay base t [siteAt 24]
      (Libp2p.YamuxHeader.RISCV64.put
        (Libp2p.YamuxHeader.RISCV64.put (Libp2p.YamuxHeader.RISCV64.prepared base 24 t) .nextPC target) .PC target) ∧
    Frame p output s
      (Libp2p.YamuxHeader.RISCV64.put
        (Libp2p.YamuxHeader.RISCV64.put (Libp2p.YamuxHeader.RISCV64.prepared base 24 t) .nextPC target) .PC target) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨compQ, landingQ⟩ := boundary.profile _ (frame.prepared base 24).stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 24
  refine ⟨return_fetched target (frame.image_preserved boundary loaded) even ⟨comp, landing⟩
    ⟨compQ, landingQ⟩ pc link aligned word lower higher, ?_⟩
  exact (((frame.prepared base 24).put .nextPC _ rfl).put .PC _ rfl)

end Libp2p.YamuxHeader.RISCV64
