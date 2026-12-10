import Proofs.ObservedRISCV64

namespace Libp2p.Observed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (Machine Encoding.width executeScalar patchWord_regs address_offset OrdinaryByteWrite OrdinaryWordWrite patchByte patchWord)

def siteAt (index : Fin sites.length) : Site := sites[index.val]'index.isLt

def sitePC (base : Address) (index : Fin sites.length) : Address :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : Address) (index : Fin sites.length) : Address :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : Address) (index : Fin sites.length) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

/-- Registers touched by this leaf, including the architectural next PC. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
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


/-- Aligned word stores preserve the output frame when the platform maps their
    eight bytes to contiguous ordinary physical RAM. -/
theorem Frame.patchWord {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (address : Address) (word : BitVec 64)
    (inside : ∀ i < 8, output.Contains (address + BitVec.ofNat 64 i))
    (contiguous : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) = p.physical address + BitVec.ofNat 64 i)
    (ordinary : ∀ i < 8, p.ordinary (p.physical (address + BitVec.ofNat 64 i))) :
    Frame p output s (Libp2p.VarintPut.RISCV64.patchWord t (p.physical address) word) := by
  have loop (indices : List Nat) (valid : ∀ i ∈ indices, i < 8) {u : Machine}
      (framed : Frame p output s u) :
      Frame p output s (indices.foldl (fun m i => patchByte m (p.physical address + BitVec.ofNat 64 i)
        ((word >>> (8 * i)).setWidth 8)) u) := by
    induction indices generalizing u with
    | nil => exact framed
    | cons index tail ih =>
      simp only [List.foldl_cons]
      have bound : index < 8 := valid index (by simp)
      apply ih (fun j member => valid j (by simp [member]))
      rw [← contiguous index bound]
      exact framed.patch _ _ (inside index bound) (ordinary index bound)
  exact loop (List.range 8) (by simp) frame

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
  readByte : ∀ t, Stable p initial t → ∀ a, (∃ r ∈ inputs, Span r a 1) →
    ReadAt (p.view t) t a (p.physical a) 1 (.Load .Data)
  readUnmaskedByte : ∀ t, Stable p initial t → ∀ a, (∃ r ∈ inputs, Span r a 1) →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  readUnmasked : ∀ t, Stable p initial t → ∀ a, (∃ r ∈ inputs, Span r a 8) →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → ∀ a, output.Contains a →
    OrdinaryByteWrite t a (p.physical a)
  writeWord : ∀ t, Stable p initial t → ∀ a, Span output a 8 → a.toNat % 8 = 0 →
    OrdinaryWordWrite t a (p.physical a)
  contiguousWord : ∀ a, Span output a 8 → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinaryOutput : ∀ a, output.Contains a → p.ordinary (p.physical a)
  separateCode : ∀ a, output.Contains a → ∀ i, i < imageBytes.length →
    p.physical a ≠ p.physical (base + BitVec.ofNat 64 i)
  separateInput : ∀ a, output.Contains a → ∀ input ∈ inputs, ∀ b, input.Contains b →
    p.physical a ≠ p.physical b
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
    (index : Fin sites.length) :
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
    (frame : Frame p output s t) (base : Address) (index : Fin sites.length) :
    Frame p output s (Libp2p.Observed.RISCV64.prepared base index t) :=
  frame.put .nextPC _ rfl

theorem Frame.prepared_write_grant {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (index : Fin sites.length) (a : Address) (inside : output.Contains a) :
    OrdinaryByteWrite (Libp2p.Observed.RISCV64.prepared base index t) a (p.physical a) :=
  boundary.write _ (frame.prepared base index).stable a inside

/-- Word grants remain valid at each prepared instruction state. -/
theorem Frame.prepared_word_grant {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (index : Fin sites.length) (a : Address)
    (inside : Span output a 8) (aligned : a.toNat % 8 = 0) :
    OrdinaryWordWrite (Libp2p.Observed.RISCV64.prepared base index t) a (p.physical a) :=
  boundary.writeWord _ (frame.prepared base index).stable a inside aligned

/-- A granted aligned word store preserves mapping and output isolation. -/
theorem Frame.patchWord_boundary {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (address : Address) (word : BitVec 64)
    (inside : Span output address 8) :
    Frame p output s (Libp2p.VarintPut.RISCV64.patchWord t (p.physical address) word) := by
  apply frame.patchWord address word
  · exact inside
  · exact boundary.contiguousWord address inside
  · intro i hi
    exact boundary.ordinaryOutput _ (inside i hi)

def writeAdvanced (base : BitVec 64) (index : Fin sites.length) (s : Machine)
    (register : Register) (value : RegisterType register) : Machine :=
  put (put (prepared base index s) register value) .PC (sequentialTarget base index)

/-- A scalar register write advances one fetched site. -/
theorem write_step {mapping : LinuxMapping} {before : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run before = .ok true before)
    (landing : (currentlyEnabled .Ext_Zicfilp).run before = .ok false before)
    (index : Fin sites.length) (atPC : before.regs.get? .PC = some (sitePC base index))
    (word : OrdinaryRead mapping before (sitePC base index) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping before (sitePC base index) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping before (sitePC base index + 2#64) 2 (.InstructionFetch ()))
    (register : Register) (value : RegisterType register) (notPC : .nextPC ≠ register)
    (handler : (executeScalar (Libp2p.Observed.RISCV64.lower (siteAt index).instr)).run (prepared base index before) =
      .ok (.Retire_Success ()) (put (prepared base index before) register value)) :
    Replay base before [siteAt index] (writeAdvanced base index before register value) := by
  have member : siteAt index ∈ sites := List.getElem_mem index.isLt
  have next : (put (prepared base index before) register value).regs.get? .nextPC =
      some (sequentialTarget base index) := by
    change (Discv5.RISCV64.LinuxRAM.put (prepared base index before) register value).regs.get? .nextPC = _
    rw [read_put_other _ _ _ _ notPC]
    exact read_put before .nextPC _
  exact fetched_step image even compressed landing member atPC word lower higher handler _ next

/-- A word update advances a fetched instruction while preserving its next PC. -/
theorem word_step {mapping : LinuxMapping} {before : Machine} {base physical value : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run before = .ok true before)
    (landing : (currentlyEnabled .Ext_Zicfilp).run before = .ok false before)
    (index : Fin sites.length) (atPC : before.regs.get? .PC = some (sitePC base index))
    (word : OrdinaryRead mapping before (sitePC base index) 4 (.InstructionFetch ()))
    (lo : OrdinaryRead mapping before (sitePC base index) 2 (.InstructionFetch ()))
    (hi : OrdinaryRead mapping before (sitePC base index + 2#64) 2 (.InstructionFetch ()))
    (handler : (executeScalar (Libp2p.Observed.RISCV64.lower (siteAt index).instr)).run (prepared base index before) =
      .ok (.Retire_Success ()) (patchWord (prepared base index before) physical value)) :
    Replay base before [siteAt index] (put (patchWord (prepared base index before) physical value) .PC (sequentialTarget base index)) := by
  have member : siteAt index ∈ sites := List.getElem_mem index.isLt
  have next : (patchWord (prepared base index before) physical value).regs.get? .nextPC =
      some (sequentialTarget base index) := by
    rw [patchWord_regs]
    exact read_put before .nextPC _
  exact fetched_step image even compressed landing member atPC word lo hi handler _ next

theorem Frame.registerStep {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (code : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (index : Fin sites.length)
    (pc : t.regs.get? .PC = some (sitePC base index))
    (r : Register) (value : RegisterType r) (volatileReg : volatile r = true)
    (notPC : .nextPC ≠ r)
    (handler : (executeScalar (lower (siteAt index).instr)).run (Libp2p.Observed.RISCV64.prepared base index t) =
      .ok (.Retire_Success ()) (Discv5.RISCV64.LinuxRAM.put (Libp2p.Observed.RISCV64.prepared base index t) r value)) :
    Replay base t [siteAt index] (writeAdvanced base index t r value) ∧
      Frame p output s (writeAdvanced base index t r value) := by
  obtain ⟨compressed, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary code index
  exact ⟨write_step (frame.image_preserved boundary loaded) even compressed landing index pc
      word lo hi r value notPC handler,
    (((frame.prepared base index).put r value volatileReg).put .PC _ rfl)⟩

theorem Frame.branchStep {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (code : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (index : Fin sites.length)
    (pc : t.regs.get? .PC = some (sitePC base index)) (target : Address)
    (handler : (executeScalar (lower (siteAt index).instr)).run (Libp2p.Observed.RISCV64.prepared base index t) =
      .ok (.Retire_Success ()) (Discv5.RISCV64.LinuxRAM.put (Libp2p.Observed.RISCV64.prepared base index t) .nextPC target)) :
    Replay base t [siteAt index] (Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put (Libp2p.Observed.RISCV64.prepared base index t) .nextPC target) .PC target) ∧
      Frame p output s (Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put (Libp2p.Observed.RISCV64.prepared base index t) .nextPC target) .PC target) := by
  obtain ⟨compressed, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary code index
  exact ⟨fetched_step (frame.image_preserved boundary loaded) even compressed landing
      (List.getElem_mem index.isLt) pc word lo hi handler target (read_put _ _ _),
    (((frame.prepared base index).put .nextPC target rfl).put .PC _ rfl)⟩

theorem Frame.wordStoreStep {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (code : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (index : Fin sites.length)
    (pc : t.regs.get? .PC = some (sitePC base index))
    (address value : Address) (inside : Span output address 8)
    (handler : (executeScalar (lower (siteAt index).instr)).run (Libp2p.Observed.RISCV64.prepared base index t) =
      .ok (.Retire_Success ()) (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.Observed.RISCV64.prepared base index t) (p.physical address) value)) :
    let after := Discv5.RISCV64.LinuxRAM.put (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.Observed.RISCV64.prepared base index t) (p.physical address) value) .PC
      (sequentialTarget base index)
    Replay base t [siteAt index] after ∧ Frame p output s after := by
  obtain ⟨compressed, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary code index
  exact ⟨word_step (frame.image_preserved boundary loaded) even compressed landing index
      pc word lo hi handler, ((frame.prepared base index).patchWord_boundary boundary address value inside).put .PC _ rfl⟩

theorem Frame.byteStoreStep {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (code : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (index : Fin sites.length)
    (pc : t.regs.get? .PC = some (sitePC base index))
    (address : Address) (value : BitVec 8) (inside : output.Contains address)
    (handler : (executeScalar (lower (siteAt index).instr)).run (Libp2p.Observed.RISCV64.prepared base index t) =
      .ok (.Retire_Success ()) (Libp2p.VarintPut.RISCV64.patchByte (Libp2p.Observed.RISCV64.prepared base index t) (p.physical address) value)) :
    let after := Discv5.RISCV64.LinuxRAM.put (Libp2p.VarintPut.RISCV64.patchByte (Libp2p.Observed.RISCV64.prepared base index t) (p.physical address) value) .PC
      (sequentialTarget base index)
    Replay base t [siteAt index] after ∧ Frame p output s after := by
  obtain ⟨compressed, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary code index
  have next : (Libp2p.VarintPut.RISCV64.patchByte (Libp2p.Observed.RISCV64.prepared base index t) (p.physical address) value).regs.get? .nextPC =
      some (sequentialTarget base index) := read_put _ _ _
  exact ⟨fetched_step (frame.image_preserved boundary loaded) even compressed landing
      (List.getElem_mem index.isLt) pc word lo hi handler _ next,
    (((frame.prepared base index).patch address value inside (boundary.ordinaryOutput _ inside)).put .PC _ rfl)⟩

theorem Replay.append {base : Address} {s t u : Machine} {left right : List Site}
    (a : Replay base s left t) (b : Replay base t right u) :
    Replay base s (left ++ right) u := by
  induction a with
  | done => exact b
  | next site mem atPC fetched decoded retired _ ih =>
    exact .next site mem atPC fetched decoded retired (ih b)

theorem Replay.starts {base : Address} {s t : Machine} {site : Site} {rest : List Site}
    (replay : Replay base s (site :: rest) t) :
    s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
  cases replay with
  | next _ _ pc _ _ _ _ => exact pc

#print axioms Frame.registerStep
#print axioms Frame.branchStep
#print axioms Frame.wordStoreStep
#print axioms Frame.byteStoreStep

end Libp2p.Observed.RISCV64
