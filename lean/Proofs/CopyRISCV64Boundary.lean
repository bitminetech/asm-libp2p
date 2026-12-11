import Proofs.CopyRISCV64LoopMemory
import Models.RISCV64Placement

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite OrdinaryByteWrite patchByte patchWord)

/-- Registers touched by this leaf, including the architectural next PC. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x28 | .x29 | .x30 => true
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
  read : ∀ t, Stable p initial t → ∀ a n, (n = 1 ∨ n = 8) →
    (∃ r ∈ inputs, Span r a n) → (n = 8 → a.toNat % 8 = 0) →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a n, (∃ r ∈ inputs, Span r a n) →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → UserRAM t
  write : ∀ t, Stable p initial t → ∀ a, Span output a 8 →
    a.toNat % 8 = 0 → OrdinaryWordWrite t a (p.physical a)
  writeByte : ∀ t, Stable p initial t → ∀ a, output.Contains a → OrdinaryByteWrite t a (p.physical a)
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
  unfold Libp2p.VarintPut.RISCV64.patchWord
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
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    {i : Index} (pc : t.regs.get? .PC = some (sitePC base i)) : CodeAt (p.view t) base i t := by
  obtain ⟨word, lower, higher⟩ := frame.site_grants boundary valid i
  obtain ⟨compressed, landing⟩ := boundary.profile _ frame.stable
  exact ⟨frame.image_preserved boundary loaded, even, compressed, landing, pc, word, lower, higher⟩

theorem Frame.staged {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (base : Address) (i : Index) : Frame p output s (staged base i t) :=
  frame.put .nextPC _ rfl

theorem Frame.linear {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (base : Address) (i : Index) (r : GPR) (v : Word) :
    Frame p output s (linearState base i r v t) := by
  unfold linearState GPR.set
  have permitted : volatile r.reg = true := by cases r <;> rfl
  exact (((frame.staged base i).put r.reg (r.cast v) permitted).put .PC _ rfl)

theorem Frame.branch {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (base : Address) (i target : Index) :
    Frame p output s (branchState base i target t) :=
  (((frame.staged base i).put .nextPC _ rfl).put .PC _ rfl)

structure InvocationCode (p : Placement) (base : Address) (initial : Machine) : Prop where
  valid : (⟨base, executableExtent⟩ : Region).Valid
  image : ImageMapped (p.view initial) base
  even : base.toNat % 2 = 0

theorem sitePC_even {base : Address} (even : base.toNat % 2 = 0) (i : Index) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 :=
  Libp2p.VarintLength.RISCV64.aligned_offset base even _ (site_bounds (siteMember i)).2.1

def fallthrough (base : Address) (i : Index) (s : Machine) : Machine :=
  put (staged base i s) .PC (sequentialTarget base i)

def testedState (base : Address) (i target : Index) (take : Bool) (s : Machine) : Machine :=
  if take then branchState base i target s else fallthrough base i s

@[simp] theorem testedState_get {base : Address} {i target : Index} {take : Bool} {s : Machine}
    {q : GPR} : q.get (testedState base i target take s) = q.get s := by
  cases take <;> simp [testedState, fallthrough, GPR.getPC, staged, GPR.getNext]

theorem Frame.tested {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (base : Address) (i target : Index) (take : Bool) :
    Frame p output s (testedState base i target take t) := by
  cases take
  · exact (frame.staged base i).put .PC _ rfl
  · exact frame.branch base i target

end Libp2p.Copy.RISCV64
