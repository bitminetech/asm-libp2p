import Proofs.VarintLengthRISCV64RAM
import Models.RISCV64Placement

namespace Libp2p.VarintLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Registers touched by this leaf, including the architectural next PC. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 => true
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
  write : ∀ t, Stable p initial t → ∀ a, Span output a 8 →
    a.toNat % 8 = 0 → OrdinaryWordWrite t a (p.physical a)
  contiguousOutput : ∀ a, Span output a 8 → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinaryOutput : ∀ a, output.Contains a → p.ordinary (p.physical a)
  separateCode : ∀ a, output.Contains a → ∀ i, i < image.length →
    p.physical a ≠ p.physical (base + BitVec.ofNat 64 i)
  distinctOutput : ∀ a b, output.Contains a → output.Contains b →
    p.physical a = p.physical b → a = b

/-- The real eight-byte Sail store preserves the same RAM mapping frame. -/
theorem Frame.patchWord {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (a word : Address) (inside : Span output a 8) :
    Frame p output s (patchWord t (p.physical a) word) := by
  have go (indices : List Nat) (valid : ∀ i ∈ indices, i < 8) (state : Machine)
      (current : Frame p output s state) :
      Frame p output s (indices.foldl (fun m i => patchByte m (p.physical a + BitVec.ofNat 64 i)
        ((word >>> (8 * i)).setWidth 8)) state) := by
    induction indices generalizing state with
    | nil => exact current
    | cons i rest ih =>
      have bound : i < 8 := valid i (by simp)
      have inOutput := inside i bound
      have physical := boundary.contiguousOutput a inside i bound
      have next : Frame p output s (patchByte state (p.physical a + BitVec.ofNat 64 i)
          ((word >>> (8 * i)).setWidth 8)) := by
        rw [← physical]
        exact current.patch (a + BitVec.ofNat 64 i) _ inOutput (boundary.ordinaryOutput _ inOutput)
      exact ih (fun j member => valid j (by simp [member])) _ next
  unfold Libp2p.VarintLength.RISCV64.patchWord
  exact go (List.range 8) (by intro i member; simpa using member) t frame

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
    (index : Fin 10) :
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
    (frame : Frame p output s t) (base : Address) (index : Fin 10) :
    Frame p output s (Libp2p.VarintLength.RISCV64.prepared base index t) :=
  frame.put .nextPC _ rfl

theorem Frame.prepared_write_grant {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (index : Fin 10) (a : Address) (inside : Span output a 8)
    (aligned : a.toNat % 8 = 0) :
    OrdinaryWordWrite (Libp2p.VarintLength.RISCV64.prepared base index t) a (p.physical a) :=
  boundary.write _ (frame.prepared base index).stable a inside aligned

/-- Fetched input load from the stable ordinary-RAM boundary. -/
theorem Frame.load {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 0)) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8)
    (pointer : (Libp2p.VarintLength.RISCV64.prepared base 0 t).regs.get? .x10 = some address) :
    Replay base t [observe base (siteAt 0) t] (writeAdvanced base 0 t .x5 (mappedBytes (p.view t) address 8)) ∧
    Frame p output s (writeAdvanced base 0 t .x5 (mappedBytes (p.view t) address 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 0
  have stable := (frame.prepared base 0).stable
  obtain ⟨status, mode, atStatus, mp, user, translateMode⟩ := boundary.dataProfile _ stable
  have read := (boundary.read _ stable address loan aligned).ordinary
  change OrdinaryRead (p.view t) (Libp2p.VarintLength.RISCV64.prepared base 0 t) address 8 (.Load .Data) at read
  have unmasked := boundary.readUnmasked _ stable address loan
  exact ⟨load_from_RAM (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ pc word lower higher
    status mode atStatus mp user translateMode read aligned pointer unmasked,
    ((frame.prepared base 0).put .x5 _ rfl).put .PC _ rfl⟩

theorem Frame.initialize {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 1)) :
    Replay base t [observe base (siteAt 1) t] (writeAdvanced base 1 t .x6 1#64) ∧
    Frame p output s (writeAdvanced base 1 t .x6 1#64) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 1
  exact ⟨initialize_fetched (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ pc word lower higher,
    ((frame.prepared base 1).put .x6 _ rfl).put .PC _ rfl⟩

theorem Frame.threshold {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 2)) :
    Replay base t [observe base (siteAt 2) t] (writeAdvanced base 2 t .x7 128#64) ∧
    Frame p output s (writeAdvanced base 2 t .x7 128#64) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 2
  exact ⟨threshold_fetched (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ pc word lower higher,
    ((frame.prepared base 2).put .x7 _ rfl).put .PC _ rfl⟩

theorem Frame.shift {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 4)) (known : t.regs.get? .x5 = some value) :
    Replay base t [observe base (siteAt 4) t] (writeAdvanced base 4 t .x5 (value >>> 7)) ∧
    Frame p output s (writeAdvanced base 4 t .x5 (value >>> 7)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 4
  exact ⟨shift_fetched value (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ pc known word lower higher,
    ((frame.prepared base 4).put .x5 _ rfl).put .PC _ rfl⟩

theorem Frame.increment {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : BitVec 64)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (known : t.regs.get? .x6 = some value) :
    Replay base t [observe base (siteAt 5) t] (writeAdvanced base 5 t .x6 (value + 1#64)) ∧
    Frame p output s (writeAdvanced base 5 t .x6 (value + 1#64)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 5
  exact ⟨increment_fetched value (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ pc known word lower higher,
    ((frame.prepared base 5).put .x6 _ rfl).put .PC _ rfl⟩

theorem Frame.zero {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 8)) :
    Replay base t [observe base (siteAt 8) t] (writeAdvanced base 8 t .x10 0#64) ∧
    Frame p output s (writeAdvanced base 8 t .x10 0#64) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 8
  exact ⟨zero_fetched (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ pc word lower higher,
    ((frame.prepared base 8).put .x10 _ rfl).put .PC _ rfl⟩

theorem Frame.store {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : Address)
    (pc : t.regs.get? .PC = some (sitePC base 7)) (known : t.regs.get? .x6 = some value)
    (aligned : address.toNat % 8 = 0) (inside : Span output address 8)
    (pointer : (Libp2p.VarintLength.RISCV64.prepared base 7 t).regs.get? .x11 = some address) :
    Replay base t [observe base (siteAt 7) t]
      (Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.patchWord (Libp2p.VarintLength.RISCV64.prepared base 7 t) (p.physical address) value) .PC (sequentialTarget base 7)) ∧
    Frame p output s
      (Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.patchWord (Libp2p.VarintLength.RISCV64.prepared base 7 t) (p.physical address) value) .PC (sequentialTarget base 7)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 7
  have grant := frame.prepared_write_grant boundary 7 address inside aligned
  refine ⟨store_from_RAM value (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ pc known
    word lower higher grant aligned pointer, ?_⟩
  exact (((frame.prepared base 7).patchWord boundary address value inside).put .PC _ rfl)

theorem Frame.branch {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : Address)
    (pc : t.regs.get? .PC = some (sitePC base 3)) (known : t.regs.get? .x5 = some value)
    (threshold : t.regs.get? .x7 = some 128#64)
    (aligned : Sail.BitVec.access (sitePC base 3 + 12#64) 0 = 0#1) :
    let target := if value.toNat < 128 then sitePC base 3 + 12#64 else sequentialTarget base 3
    let q := Libp2p.VarintLength.RISCV64.prepared base 3 t
    let written := if value.toNat < 128 then Libp2p.VarintLength.RISCV64.put q .nextPC target else q
    Replay base t [observe base (siteAt 3) t] (Libp2p.VarintLength.RISCV64.put written .PC target) ∧ Frame p output s (Libp2p.VarintLength.RISCV64.put written .PC target) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨compQ, landingQ⟩ := boundary.profile _ (frame.prepared base 3).stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 3
  refine ⟨branch_fetched value (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ ⟨compQ, landingQ⟩
    pc known threshold aligned word lower higher, ?_⟩
  by_cases done : value.toNat < 128
  · simp only [done, if_true]
    exact (((frame.prepared base 3).put .nextPC _ rfl).put .PC _ rfl)
  · simp only [done, if_false]
    exact ((frame.prepared base 3).put .PC _ rfl)

theorem Frame.back {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 6))
    (aligned : Sail.BitVec.access (sitePC base 6 - 10#64) 0 = 0#1) :
    let target := sitePC base 6 - 10#64
    let written := Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.prepared base 6 t) .nextPC target
    Replay base t [observe base (siteAt 6) t] (Libp2p.VarintLength.RISCV64.put written .PC target) ∧ Frame p output s (Libp2p.VarintLength.RISCV64.put written .PC target) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨compQ, landingQ⟩ := boundary.profile _ (frame.prepared base 6).stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 6
  exact ⟨back_fetched (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ ⟨compQ, landingQ⟩
    pc aligned word lower higher, ((frame.prepared base 6).put .nextPC _ rfl).put .PC _ rfl⟩

theorem Frame.return_ {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (target : Address)
    (pc : t.regs.get? .PC = some (sitePC base 9)) (link : t.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    Replay base t [observe base (siteAt 9) t] (Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.prepared base 9 t) .nextPC target) .PC target) ∧
    Frame p output s (Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.put (Libp2p.VarintLength.RISCV64.prepared base 9 t) .nextPC target) .PC target) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨compQ, landingQ⟩ := boundary.profile _ (frame.prepared base 9).stable
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid 9
  exact ⟨return_fetched target (frame.image_preserved boundary loaded) even ⟨comp, landing⟩ ⟨compQ, landingQ⟩
    pc link aligned word lower higher, ((frame.prepared base 9).put .nextPC _ rfl).put .PC _ rfl⟩

end Libp2p.VarintLength.RISCV64
