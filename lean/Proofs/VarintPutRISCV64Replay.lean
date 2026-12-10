import Proofs.VarintPutRISCV64Fetch

namespace Libp2p.VarintPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def siteAt (index : Fin 18) : Site := sites[index.val]'(by exact index.isLt)
def sitePC (base : BitVec 64) (index : Fin 18) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset
def sequentialTarget (base : BitVec 64) (index : Fin 18) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width
def prepared (base : BitVec 64) (index : Fin 18) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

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
  writeWord : ∀ t, Stable p initial t → ∀ a, Span output a 8 → a.toNat % 8 = 0 →
    OrdinaryWordWrite t a (p.physical a)
  contiguousWord : ∀ a, Span output a 8 → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinaryOutput : ∀ a, output.Contains a → p.ordinary (p.physical a)
  separateCode : ∀ a, output.Contains a → ∀ i, i < imageBytes.length →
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
    (index : Fin 18) :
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
    (frame : Frame p output s t) (base : Address) (index : Fin 18) :
    Frame p output s (Libp2p.VarintPut.RISCV64.prepared base index t) :=
  frame.put .nextPC _ rfl

theorem Frame.prepared_write_grant {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (index : Fin 18) (a : Address) (inside : output.Contains a) :
    OrdinaryByteWrite (Libp2p.VarintPut.RISCV64.prepared base index t) a (p.physical a) :=
  boundary.write _ (frame.prepared base index).stable a inside

/-- Word grants remain valid at each prepared instruction state. -/
theorem Frame.prepared_word_grant {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (index : Fin 18) (a : Address)
    (inside : Span output a 8) (aligned : a.toNat % 8 = 0) :
    OrdinaryWordWrite (Libp2p.VarintPut.RISCV64.prepared base index t) a (p.physical a) :=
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

def writeAdvanced (base : BitVec 64) (index : Fin 18) (s : Machine)
    (register : Register) (value : RegisterType register) : Machine :=
  put (put (prepared base index s) register value) .PC (sequentialTarget base index)

/-- A scalar register write advances one fetched site. -/
theorem write_step {mapping : LinuxMapping} {before : Machine} {base : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run before = .ok true before)
    (landing : (currentlyEnabled .Ext_Zicfilp).run before = .ok false before)
    (index : Fin 18) (atPC : before.regs.get? .PC = some (sitePC base index))
    (word : OrdinaryRead mapping before (sitePC base index) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping before (sitePC base index) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping before (sitePC base index + 2#64) 2 (.InstructionFetch ()))
    (register : Register) (value : RegisterType register) (notPC : .nextPC ≠ register)
    (handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt index).instr)).run (prepared base index before) =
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
    (index : Fin 18) (atPC : before.regs.get? .PC = some (sitePC base index))
    (word : OrdinaryRead mapping before (sitePC base index) 4 (.InstructionFetch ()))
    (lo : OrdinaryRead mapping before (sitePC base index) 2 (.InstructionFetch ()))
    (hi : OrdinaryRead mapping before (sitePC base index + 2#64) 2 (.InstructionFetch ()))
    (handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt index).instr)).run (prepared base index before) =
      .ok (.Retire_Success ()) (patchWord (prepared base index before) physical value)) :
    Replay base before [siteAt index] (put (patchWord (prepared base index before) physical value) .PC (sequentialTarget base index)) := by
  have member : siteAt index ∈ sites := List.getElem_mem index.isLt
  have next : (patchWord (prepared base index before) physical value).regs.get? .nextPC =
      some (sequentialTarget base index) := by
    rw [patchWord_regs]
    exact read_put before .nextPC _
  exact fetched_step image even compressed landing member atPC word lo hi handler _ next

/-- Fetch and retire the first aligned zero-fill word under one stable boundary. -/
theorem Frame.clear_first {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 1))
    (pointer : (Libp2p.VarintPut.RISCV64.prepared base 1 t).regs.get? .x11 = some out)
    (inside : Span output (out + 8#64) 8) (aligned : (out + 8#64).toNat % 8 = 0) :
    Replay base t [siteAt 1]
      (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.VarintPut.RISCV64.prepared base 1 t) (p.physical (out + 8#64)) 0)
        .PC (sequentialTarget base 1)) ∧
    Frame p output s
      (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.VarintPut.RISCV64.prepared base 1 t) (p.physical (out + 8#64)) 0)
        .PC (sequentialTarget base 1)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary valid 1
  have ram := frame.prepared_word_grant boundary 1 (out + 8#64) inside aligned
  have effect := execute_clear_from_RAM (8#12) ram aligned pointer
  have handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt 1).instr)).run
      (Libp2p.VarintPut.RISCV64.prepared base 1 t) = .ok (.Retire_Success ())
        (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.VarintPut.RISCV64.prepared base 1 t) (p.physical (out + 8#64)) 0) := by
    exact effect
  refine ⟨word_step (frame.image_preserved boundary loaded) even comp landing 1 pc word lo hi handler, ?_⟩
  exact ((frame.prepared base 1).patchWord_boundary boundary (out + 8#64) 0 inside).put .PC _ rfl
/-- Fetch and retire the second aligned zero-fill word under one stable boundary. -/
theorem Frame.clear_second {p : Placement} {s t : Machine} {base out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 2))
    (pointer : (Libp2p.VarintPut.RISCV64.prepared base 2 t).regs.get? .x11 = some out)
    (inside : Span output (out + 16#64) 8) (aligned : (out + 16#64).toNat % 8 = 0) :
    Replay base t [siteAt 2]
      (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.VarintPut.RISCV64.prepared base 2 t) (p.physical (out + 16#64)) 0)
        .PC (sequentialTarget base 2)) ∧
    Frame p output s
      (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.VarintPut.RISCV64.prepared base 2 t) (p.physical (out + 16#64)) 0)
        .PC (sequentialTarget base 2)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary valid 2
  have ram := frame.prepared_word_grant boundary 2 (out + 16#64) inside aligned
  have effect := execute_clear_from_RAM (16#12) ram aligned pointer
  have handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt 2).instr)).run
      (Libp2p.VarintPut.RISCV64.prepared base 2 t) = .ok (.Retire_Success ())
        (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.VarintPut.RISCV64.prepared base 2 t) (p.physical (out + 16#64)) 0) := by
    exact effect
  refine ⟨word_step (frame.image_preserved boundary loaded) even comp landing 2 pc word lo hi handler, ?_⟩
  exact ((frame.prepared base 2).patchWord_boundary boundary (out + 16#64) 0 inside).put .PC _ rfl

/-- A byte update advances a fetched instruction while preserving its next PC. -/
theorem byte_step {mapping : LinuxMapping} {before : Machine} {base physical : Address} {value : BitVec 8}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run before = .ok true before)
    (landing : (currentlyEnabled .Ext_Zicfilp).run before = .ok false before)
    (index : Fin 18) (atPC : before.regs.get? .PC = some (sitePC base index))
    (word : OrdinaryRead mapping before (sitePC base index) 4 (.InstructionFetch ()))
    (lo : OrdinaryRead mapping before (sitePC base index) 2 (.InstructionFetch ()))
    (hi : OrdinaryRead mapping before (sitePC base index + 2#64) 2 (.InstructionFetch ()))
    (handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt index).instr)).run (prepared base index before) =
      .ok (.Retire_Success ()) (patchByte (prepared base index before) physical value)) :
    Replay base before [siteAt index] (put (patchByte (prepared base index before) physical value) .PC (sequentialTarget base index)) := by
  have member : siteAt index ∈ sites := List.getElem_mem index.isLt
  have next : (patchByte (prepared base index before) physical value).regs.get? .nextPC =
      some (sequentialTarget base index) := by
    exact read_put before .nextPC _
  exact fetched_step image even compressed landing member atPC word lo hi handler _ next

/-- Fetch and retire the continuing-loop byte store under the stable boundary. -/
theorem Frame.store_continued {p : Placement} {s t : Machine} {base out value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 7))
    (pointer : (Libp2p.VarintPut.RISCV64.prepared base 7 t).regs.get? .x13 = some out)
    (read : (rX_bits (.Regidx 10)).run (Libp2p.VarintPut.RISCV64.prepared base 7 t) = .ok value (Libp2p.VarintPut.RISCV64.prepared base 7 t))
    (inside : output.Contains out) :
    Replay base t [siteAt 7]
      (Libp2p.VarintPut.RISCV64.put (patchByte (Libp2p.VarintPut.RISCV64.prepared base 7 t) (p.physical out) (value.truncate 8))
        .PC (sequentialTarget base 7)) ∧
    Frame p output s
      (Libp2p.VarintPut.RISCV64.put (patchByte (Libp2p.VarintPut.RISCV64.prepared base 7 t) (p.physical out) (value.truncate 8))
        .PC (sequentialTarget base 7)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary valid 7
  have ram := frame.prepared_write_grant boundary 7 out inside
  have handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt 7).instr)).run
      (Libp2p.VarintPut.RISCV64.prepared base 7 t) = .ok (.Retire_Success ())
        (patchByte (Libp2p.VarintPut.RISCV64.prepared base 7 t) (p.physical out) (value.truncate 8)) := by
    exact execute_store_byte_from_RAM (.Regidx 10) ram pointer read
  refine ⟨byte_step (frame.image_preserved boundary loaded) even comp landing 7 pc word lo hi handler, ?_⟩
  exact ((frame.prepared base 7).patch out (value.truncate 8) inside (boundary.ordinaryOutput _ inside)).put .PC _ rfl
/-- Fetch and retire the terminal byte store under the stable boundary. -/
theorem Frame.store_terminal {p : Placement} {s t : Machine} {base out value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 11))
    (pointer : (Libp2p.VarintPut.RISCV64.prepared base 11 t).regs.get? .x13 = some out)
    (read : (rX_bits (.Regidx 12)).run (Libp2p.VarintPut.RISCV64.prepared base 11 t) = .ok value (Libp2p.VarintPut.RISCV64.prepared base 11 t))
    (inside : output.Contains out) :
    Replay base t [siteAt 11]
      (Libp2p.VarintPut.RISCV64.put (patchByte (Libp2p.VarintPut.RISCV64.prepared base 11 t) (p.physical out) (value.truncate 8))
        .PC (sequentialTarget base 11)) ∧
    Frame p output s
      (Libp2p.VarintPut.RISCV64.put (patchByte (Libp2p.VarintPut.RISCV64.prepared base 11 t) (p.physical out) (value.truncate 8))
        .PC (sequentialTarget base 11)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary valid 11
  have ram := frame.prepared_write_grant boundary 11 out inside
  have handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt 11).instr)).run
      (Libp2p.VarintPut.RISCV64.prepared base 11 t) = .ok (.Retire_Success ())
        (patchByte (Libp2p.VarintPut.RISCV64.prepared base 11 t) (p.physical out) (value.truncate 8)) := by
    exact execute_store_byte_from_RAM (.Regidx 12) ram pointer read
  refine ⟨byte_step (frame.image_preserved boundary loaded) even comp landing 11 pc word lo hi handler, ?_⟩
  exact ((frame.prepared base 11).patch out (value.truncate 8) inside (boundary.ordinaryOutput _ inside)).put .PC _ rfl

/-- Fetch and retire the final length word under the stable boundary. -/
theorem Frame.store_length {p : Placement} {s t : Machine} {base out value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 15))
    (pointer : (Libp2p.VarintPut.RISCV64.prepared base 15 t).regs.get? .x11 = some out)
    (known : (Libp2p.VarintPut.RISCV64.prepared base 15 t).regs.get? .x13 = some value)
    (inside : Span output out 8) (aligned : out.toNat % 8 = 0) :
    Replay base t [siteAt 15]
      (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.patchWord
        (Libp2p.VarintPut.RISCV64.prepared base 15 t) (p.physical out) value) .PC (sequentialTarget base 15)) ∧
    Frame p output s
      (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.patchWord
        (Libp2p.VarintPut.RISCV64.prepared base 15 t) (p.physical out) value) .PC (sequentialTarget base 15)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary valid 15
  have ram := frame.prepared_word_grant boundary 15 out inside aligned
  have handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt 15).instr)).run
      (Libp2p.VarintPut.RISCV64.prepared base 15 t) = .ok (.Retire_Success ())
        (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.VarintPut.RISCV64.prepared base 15 t) (p.physical out) value) := by
    exact execute_store_from_RAM ram aligned pointer known
  refine ⟨word_step (frame.image_preserved boundary loaded) even comp landing 15 pc word lo hi handler, ?_⟩
  exact ((frame.prepared base 15).patchWord_boundary boundary out value inside).put .PC _ rfl

/-- Any scalar register update can be replayed while retaining the RAM frame. -/
theorem Frame.register_step {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (index : Fin 18) (pc : t.regs.get? .PC = some (sitePC base index))
    (r : Register) (value : RegisterType r) (notPC : .nextPC ≠ r) (permitted : volatile r = true)
    (handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt index).instr)).run
      (Libp2p.VarintPut.RISCV64.prepared base index t) =
        .ok (.Retire_Success ()) (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.prepared base index t) r value)) :
    Replay base t [siteAt index] (writeAdvanced base index t r value) ∧
      Frame p output s (writeAdvanced base index t r value) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary valid index
  refine ⟨write_step (frame.image_preserved boundary loaded) even comp landing index pc word lo hi r value notPC handler, ?_⟩
  exact ((frame.prepared base index).put r value permitted).put .PC _ rfl

theorem Frame.threshold {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 4))  :
    Replay base t [siteAt 4] (writeAdvanced base 4 t .x14 (128#64)) ∧
      Frame p output s (writeAdvanced base 4 t .x14 (128#64)) := by
  apply frame.register_step boundary valid loaded even 4 pc .x14 (128#64) (by decide) rfl
  exact execute_threshold _

theorem Frame.zero {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 16))  :
    Replay base t [siteAt 16] (writeAdvanced base 16 t .x10 (0#64)) ∧
      Frame p output s (writeAdvanced base 16 t .x10 (0#64)) := by
  apply frame.register_step boundary valid loaded even 16 pc .x10 (0#64) (by decide) rfl
  exact execute_zero _

theorem Frame.cursor {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 3)) (out : Address) (known : (Libp2p.VarintPut.RISCV64.prepared base 3 t).regs.get? .x11 = some out) :
    Replay base t [siteAt 3] (writeAdvanced base 3 t .x13 (out + 8#64)) ∧
      Frame p output s (writeAdvanced base 3 t .x13 (out + 8#64)) := by
  apply frame.register_step boundary valid loaded even 3 pc .x13 (out + 8#64) (by decide) rfl
  exact execute_cursor _ out known

theorem Frame.continue_byte {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 6)) (value : Address) (known : (Libp2p.VarintPut.RISCV64.prepared base 6 t).regs.get? .x12 = some value) :
    Replay base t [siteAt 6] (writeAdvanced base 6 t .x10 (value ||| 128#64)) ∧
      Frame p output s (writeAdvanced base 6 t .x10 (value ||| 128#64)) := by
  apply frame.register_step boundary valid loaded even 6 pc .x10 (value ||| 128#64) (by decide) rfl
  exact execute_continued_byte _ value known

theorem Frame.shift {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 9)) (value : Address) (known : (Libp2p.VarintPut.RISCV64.prepared base 9 t).regs.get? .x12 = some value) :
    Replay base t [siteAt 9] (writeAdvanced base 9 t .x12 (value >>> 7)) ∧
      Frame p output s (writeAdvanced base 9 t .x12 (value >>> 7)) := by
  apply frame.register_step boundary valid loaded even 9 pc .x12 (value >>> 7) (by decide) rfl
  exact execute_shift _ value known

theorem Frame.increment_continued {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 8)) (value : Address) (known : (Libp2p.VarintPut.RISCV64.prepared base 8 t).regs.get? .x13 = some value) :
    Replay base t [siteAt 8] (writeAdvanced base 8 t .x13 (value + 1#64)) ∧
      Frame p output s (writeAdvanced base 8 t .x13 (value + 1#64)) := by
  apply frame.register_step boundary valid loaded even 8 pc .x13 (value + 1#64) (by decide) rfl
  exact execute_increment _ value known

theorem Frame.increment_terminal {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 12)) (value : Address) (known : (Libp2p.VarintPut.RISCV64.prepared base 12 t).regs.get? .x13 = some value) :
    Replay base t [siteAt 12] (writeAdvanced base 12 t .x13 (value + 1#64)) ∧
      Frame p output s (writeAdvanced base 12 t .x13 (value + 1#64)) := by
  apply frame.register_step boundary valid loaded even 12 pc .x13 (value + 1#64) (by decide) rfl
  exact execute_increment _ value known

theorem Frame.subtract {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 13)) (cursor out : Address)
    (atCursor : (Libp2p.VarintPut.RISCV64.prepared base 13 t).regs.get? .x13 = some cursor)
    (atOut : (Libp2p.VarintPut.RISCV64.prepared base 13 t).regs.get? .x11 = some out) :
    Replay base t [siteAt 13] (writeAdvanced base 13 t .x13 (cursor - out)) ∧
      Frame p output s (writeAdvanced base 13 t .x13 (cursor - out)) := by
  apply frame.register_step boundary valid loaded even 13 pc .x13 (cursor - out) (by decide) rfl
  exact execute_subtract _ cursor out atCursor atOut

theorem Frame.subtract_prefix {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 14)) (distance : Address)
    (known : (Libp2p.VarintPut.RISCV64.prepared base 14 t).regs.get? .x13 = some distance) :
    Replay base t [siteAt 14] (writeAdvanced base 14 t .x13 (distance - 8#64)) ∧
      Frame p output s (writeAdvanced base 14 t .x13 (distance - 8#64)) := by
  apply frame.register_step boundary valid loaded even 14 pc .x13 (distance - 8#64) (by decide) rfl
  exact execute_subtract_prefix _ distance known

/-- Fetch and retire the input load from the live mapped input buffer. -/
theorem Frame.load_input {p : Placement} {s t : Machine} {base input : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 0))
    (pointer : (Libp2p.VarintPut.RISCV64.prepared base 0 t).regs.get? .x10 = some input)
    (inside : ∃ r ∈ inputs, Span r input 8) (aligned : input.toNat % 8 = 0) :
    let value := mappedBytes (p.view (Libp2p.VarintPut.RISCV64.prepared base 0 t)) input 8
    Replay base t [siteAt 0] (writeAdvanced base 0 t .x12 value) ∧
      Frame p output s (writeAdvanced base 0 t .x12 value) := by
  let state := Libp2p.VarintPut.RISCV64.prepared base 0 t
  have stable := (frame.prepared base 0).stable
  obtain ⟨status, mode, atStatus, mp, user, translateMode⟩ := boundary.dataProfile state stable
  have ram := (boundary.read state stable input inside aligned).ordinary
  have unmasked := boundary.readUnmasked state stable input inside
  have handler := execute_load_from_RAM status mode atStatus mp user translateMode ram aligned pointer unmasked
  exact frame.register_step boundary valid loaded even 0 pc .x12 _ (by decide) rfl handler

/-- Fetch and retire either direction of the unsigned threshold branch. -/
theorem Frame.branch {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (value : Address)
    (atValue : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x12 = some value)
    (atThreshold : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x14 = some 128#64) :
    let mid := Libp2p.VarintPut.RISCV64.prepared base 5 t
    let target := if value.toNat < 128 then sitePC base 11 else sequentialTarget base 5
    let updated := if value.toNat < 128 then Libp2p.VarintPut.RISCV64.put mid .nextPC target else mid
    Replay base t [siteAt 5] (Libp2p.VarintPut.RISCV64.put updated .PC target) ∧
      Frame p output s (Libp2p.VarintPut.RISCV64.put updated .PC target) := by
  dsimp only
  let mid := Libp2p.VarintPut.RISCV64.prepared base 5 t
  have stable := (frame.prepared base 5).stable
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨compMid, _⟩ := boundary.profile mid stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary valid 5
  have atPC : mid.regs.get? .PC = some (sitePC base 5) := by
    change (Discv5.RISCV64.LinuxRAM.put t .nextPC _).regs.get? .PC = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact pc
  have aligned : Sail.BitVec.access (sitePC base 5 + 18#64) 0 = 0#1 := by
    have h := aligned_offset base even 36 (by decide)
    simpa [sitePC, siteAt, sites, BitVec.add_assoc] using h
  have effect := execute_branch mid (sitePC base 5) value atPC atValue atThreshold aligned compMid
  let target := if value.toNat < 128 then sitePC base 11 else sequentialTarget base 5
  let updated := if value.toNat < 128 then Libp2p.VarintPut.RISCV64.put mid .nextPC target else mid
  have next : updated.regs.get? .nextPC = some target := by
    by_cases test : value.toNat < 128
    · simp only [updated, target, test, if_true]
      exact read_put mid .nextPC _
    · simp only [updated, target, test, if_false]
      exact read_put t .nextPC _
  have handler : (executeScalar (Libp2p.VarintPut.RISCV64.lower (siteAt 5).instr)).run mid =
      .ok (.Retire_Success ()) updated := by
    by_cases test : value.toNat < 128 <;>
      simpa [updated, target, test, sitePC, siteAt, sites, BitVec.add_assoc] using effect
  have member : siteAt 5 ∈ sites := List.getElem_mem (by decide)
  have replay := fetched_step (frame.image_preserved boundary loaded) even comp landing member pc word lo hi handler target next
  have framed : Frame p output s updated := by
    by_cases test : value.toNat < 128
    · simp only [updated, target, test, if_true]
      exact (frame.prepared base 5).put .nextPC _ rfl
    · simpa only [updated, test, if_false] using frame.prepared base 5
  exact ⟨replay, framed.put .PC _ rfl⟩

/-- Fetch and retire the return to an aligned caller link. -/
theorem Frame.return_ {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (target : Address)
    (pc : t.regs.get? .PC = some (sitePC base 17)) (link : t.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    Replay base t [siteAt 17]
      (Libp2p.VarintPut.RISCV64.put
        (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.prepared base 17 t) .nextPC target) .PC target) ∧
    Frame p output s
      (Libp2p.VarintPut.RISCV64.put
        (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.prepared base 17 t) .nextPC target) .PC target) := by
  let q := Libp2p.VarintPut.RISCV64.prepared base 17 t
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨compQ, landingQ⟩ := boundary.profile q (frame.prepared base 17).stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary valid 17
  have linkQ : q.regs.get? .x1 = some target := by
    change (Discv5.RISCV64.LinuxRAM.put t .nextPC _).regs.get? .x1 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact link
  have nextQ : q.regs.get? .nextPC = some (sequentialTarget base 17) := read_put t .nextPC _
  have handler := execute_return q target (sequentialTarget base 17) linkQ nextQ aligned compQ landingQ
  have member : siteAt 17 ∈ sites := List.getElem_mem (by decide)
  have next := read_put q .nextPC target
  have replay := fetched_step (frame.image_preserved boundary loaded) even comp landing member pc word lo hi handler target next
  exact ⟨replay, ((frame.prepared base 17).put .nextPC _ rfl).put .PC _ rfl⟩

/-- Fetch and retire the compressed backward jump to the threshold. -/
theorem Frame.loop_jump {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 10)) :
    Replay base t [siteAt 10]
      (Libp2p.VarintPut.RISCV64.put
        (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.prepared base 10 t) .nextPC (sitePC base 5)) .PC (sitePC base 5)) ∧
    Frame p output s
      (Libp2p.VarintPut.RISCV64.put
        (Libp2p.VarintPut.RISCV64.put (Libp2p.VarintPut.RISCV64.prepared base 10 t) .nextPC (sitePC base 5)) .PC (sitePC base 5)) := by
  let q := Libp2p.VarintPut.RISCV64.prepared base 10 t
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨compQ, _⟩ := boundary.profile q (frame.prepared base 10).stable
  obtain ⟨word, lo, hi⟩ := frame.site_grants boundary valid 10
  have pcQ : q.regs.get? .PC = some (sitePC base 10) := by
    change (Discv5.RISCV64.LinuxRAM.put t .nextPC _).regs.get? .PC = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact pc
  have nextQ : q.regs.get? .nextPC = some (sequentialTarget base 10) := read_put t .nextPC _
  have aligned : Sail.BitVec.access (sitePC base 5) 0 = 0#1 := by
    simpa [sitePC, siteAt, sites] using aligned_offset base even 18 (by decide)
  have destination : sitePC base 10 + sign_extend (m := 64) (-16 : BitVec 21) = sitePC base 5 := by
    change base + 34#64 + (-16#64) = base + 18#64
    simp [BitVec.add_assoc]
  have handler := execute_relative_jump q (sitePC base 10) (sequentialTarget base 10)
    (sitePC base 5) (-16) pcQ nextQ destination aligned compQ
  have member : siteAt 10 ∈ sites := List.getElem_mem (by decide)
  have next := read_put q .nextPC (sitePC base 5)
  have replay := fetched_step (frame.image_preserved boundary loaded) even comp landing member pc word lo hi handler (sitePC base 5) next
  exact ⟨replay, ((frame.prepared base 10).put .nextPC _ rfl).put .PC _ rfl⟩

theorem Replay.trans {base : Address} {a b c : Machine} {x y : List Site}
    (first : Replay base a x b) (next : Replay base b y c) : Replay base a (x ++ y) c := by
  induction first with
  | done => exact next
  | next site member atPC fetched decoded retired _ ih =>
    exact .next site member atPC fetched decoded retired (ih next)

/-- A non-written register remains unchanged across an ordinary scalar step. -/
theorem writeAdvanced_read_other (base : Address) (index : Fin 18) (s : Machine)
    (r q : Register) (value : RegisterType r)
    (different : q ≠ r) (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (writeAdvanced base index s r value).regs.get? q = s.regs.get? q := by
  change (Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put
    (Discv5.RISCV64.LinuxRAM.put s .nextPC _) r value) .PC _).regs.get? q = _
  rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ different,
    read_put_other _ _ _ _ notNext]

theorem writeAdvanced_pc (base : Address) (index : Fin 18) (s : Machine)
    (r : Register) (value : RegisterType r) :
    (writeAdvanced base index s r value).regs.get? .PC = some (sequentialTarget base index) :=
  read_put _ .PC _

theorem prepared_read_other (base : Address) (index : Fin 18) (s : Machine)
    (q : Register) (notNext : q ≠ .nextPC) :
    (Libp2p.VarintPut.RISCV64.prepared base index s).regs.get? q = s.regs.get? q :=
  read_put_other _ _ _ _ notNext

def clearState (base : Address) (index : Fin 18) (s : Machine) (physical : Address) : Machine :=
  put (patchWord (prepared base index s) physical 0) .PC (sequentialTarget base index)

/-- Zero-filling a word leaves non-PC architectural registers untouched. -/
theorem clearState_read_other (base : Address) (index : Fin 18) (s : Machine) (physical : Address)
    (q : Register) (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (clearState base index s physical).regs.get? q = s.regs.get? q := by
  change (Discv5.RISCV64.LinuxRAM.put (patchWord (prepared base index s) physical 0) .PC _).regs.get? q = _
  rw [read_put_other _ _ _ _ notPC, patchWord_regs, prepared_read_other _ _ _ _ notNext]

theorem clearState_pc (base : Address) (index : Fin 18) (s : Machine) (physical : Address) :
    (clearState base index s physical).regs.get? .PC = some (sequentialTarget base index) :=
  read_put _ .PC _

theorem writeAdvanced_read_same (base : Address) (index : Fin 18) (s : Machine)
    (r : Register) (value : RegisterType r) (notPC : r ≠ .PC) :
    (writeAdvanced base index s r value).regs.get? r = some value := by
  change (Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put _ r value) .PC _).regs.get? r = _
  rw [read_put_other _ _ _ _ notPC, read_put]

/-- The input load and both zero-fill words form a fetched setup prefix. -/
theorem Frame.setup_prefix {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (readable : ∃ r ∈ inputs, Span r input 8) (inAligned : input.toNat % 8 = 0)
    (first : Span output (out + 8#64) 8) (firstAligned : (out + 8#64).toNat % 8 = 0)
    (second : Span output (out + 16#64) 8) (secondAligned : (out + 16#64).toNat % 8 = 0) :
    let value := mappedBytes (p.view (Libp2p.VarintPut.RISCV64.prepared base 0 s)) input 8
    let one := writeAdvanced base 0 s .x12 value
    let two := clearState base 1 one (p.physical (out + 8#64))
    let three := clearState base 2 two (p.physical (out + 16#64))
    Replay base s [siteAt 0, siteAt 1, siteAt 2] three ∧ Frame p output s three := by
  dsimp only
  let value := mappedBytes (p.view (Libp2p.VarintPut.RISCV64.prepared base 0 s)) input 8
  let one := writeAdvanced base 0 s .x12 value
  let two := clearState base 1 one (p.physical (out + 8#64))
  let three := clearState base 2 two (p.physical (out + 16#64))
  have initial := Frame.refl p output s
  have inPrepared : (Libp2p.VarintPut.RISCV64.prepared base 0 s).regs.get? .x10 = some input := by
    rw [prepared_read_other _ _ _ _ (by decide)]
    exact inPtr
  obtain ⟨r0, f0⟩ := initial.load_input boundary valid loaded even pc inPrepared readable inAligned
  have pc1 : one.regs.get? .PC = some (sitePC base 1) := by
    have h := writeAdvanced_pc base 0 s .x12 value
    simpa [one, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have out1 : (Libp2p.VarintPut.RISCV64.prepared base 1 one).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact outPtr
  obtain ⟨r1, f1⟩ := f0.clear_first boundary valid loaded even pc1 out1 first firstAligned
  have pc2 : two.regs.get? .PC = some (sitePC base 2) := by
    have h := clearState_pc base 1 one (p.physical (out + 8#64))
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have out2 : (Libp2p.VarintPut.RISCV64.prepared base 2 two).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), clearState_read_other _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact outPtr
  obtain ⟨r2, f2⟩ := f1.clear_second boundary valid loaded even pc2 out2 second secondAligned
  refine ⟨?_, f2⟩
  have combined := r0.trans (r1.trans r2)
  exact combined

/-- After setup, the threshold and output cursor are ready at the loop head. -/
theorem Frame.setup {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (readable : ∃ r ∈ inputs, Span r input 8) (inAligned : input.toNat % 8 = 0)
    (first : Span output (out + 8#64) 8) (firstAligned : (out + 8#64).toNat % 8 = 0)
    (second : Span output (out + 16#64) 8) (secondAligned : (out + 16#64).toNat % 8 = 0) :
    let value := mappedBytes (p.view (Libp2p.VarintPut.RISCV64.prepared base 0 s)) input 8
    let one := writeAdvanced base 0 s .x12 value
    let two := clearState base 1 one (p.physical (out + 8#64))
    let three := clearState base 2 two (p.physical (out + 16#64))
    let four := writeAdvanced base 3 three .x13 (out + 8#64)
    let five := writeAdvanced base 4 four .x14 128#64
    Replay base s [siteAt 0, siteAt 1, siteAt 2, siteAt 3, siteAt 4] five ∧
      Frame p output s five ∧ five.regs.get? .PC = some (sitePC base 5) ∧
      five.regs.get? .x12 = some value ∧ five.regs.get? .x13 = some (out + 8#64) ∧
      five.regs.get? .x14 = some 128#64 ∧ five.regs.get? .x11 = some out := by
  dsimp only
  let value := mappedBytes (p.view (Libp2p.VarintPut.RISCV64.prepared base 0 s)) input 8
  let one := writeAdvanced base 0 s .x12 value
  let two := clearState base 1 one (p.physical (out + 8#64))
  let three := clearState base 2 two (p.physical (out + 16#64))
  let four := writeAdvanced base 3 three .x13 (out + 8#64)
  let five := writeAdvanced base 4 four .x14 128#64
  obtain ⟨r0, f0⟩ := Frame.setup_prefix boundary valid loaded even pc inPtr outPtr readable inAligned
    first firstAligned second secondAligned
  have pc3 : three.regs.get? .PC = some (sitePC base 3) := by
    have h := clearState_pc base 2 two (p.physical (out + 16#64))
    simpa [three, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have out3 : three.regs.get? .x11 = some out := by
    rw [clearState_read_other _ _ _ _ _ (by decide) (by decide), clearState_read_other _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact outPtr
  have out3q : (Libp2p.VarintPut.RISCV64.prepared base 3 three).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), out3]
  obtain ⟨r3, f3⟩ := f0.cursor boundary valid loaded even pc3 out out3q
  have pc4 : four.regs.get? .PC = some (sitePC base 4) := by
    have h := writeAdvanced_pc base 3 three .x13 (out + 8#64)
    simpa [four, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  obtain ⟨r4, f4⟩ := f3.threshold boundary valid loaded even pc4
  have pc5 : five.regs.get? .PC = some (sitePC base 5) := by
    have h := writeAdvanced_pc base 4 four .x14 128#64
    simpa [five, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have v3 : three.regs.get? .x12 = some value := by
    rw [clearState_read_other _ _ _ _ _ (by decide) (by decide), clearState_read_other _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have v5 : five.regs.get? .x12 = some value := by
    rw [writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), v3]
  have cursor5 : five.regs.get? .x13 = some (out + 8#64) := by
    rw [writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have threshold5 : five.regs.get? .x14 = some 128#64 := writeAdvanced_read_same _ _ _ _ _ (by decide)
  have output5 : five.regs.get? .x11 = some out := by
    rw [writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), out3]
  exact ⟨r0.trans (r3.trans r4), f4, pc5, v5, cursor5, threshold5, output5⟩

def advanceOnly (base : Address) (index : Fin 18) (s : Machine) : Machine :=
  put (prepared base index s) .PC (sequentialTarget base index)

def byteState (base : Address) (index : Fin 18) (s : Machine) (physical : Address) (value : BitVec 8) : Machine :=
  put (patchByte (prepared base index s) physical value) .PC (sequentialTarget base index)

theorem advanceOnly_read (base : Address) (index : Fin 18) (s : Machine) (q : Register)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (advanceOnly base index s).regs.get? q = s.regs.get? q := by
  change (Discv5.RISCV64.LinuxRAM.put (prepared base index s) .PC _).regs.get? q = _
  rw [read_put_other _ _ _ _ notPC, prepared_read_other _ _ _ _ notNext]

theorem advanceOnly_pc (base : Address) (index : Fin 18) (s : Machine) :
    (advanceOnly base index s).regs.get? .PC = some (sequentialTarget base index) := read_put _ .PC _

theorem byteState_read (base : Address) (index : Fin 18) (s : Machine) (physical : Address) (value : BitVec 8)
    (q : Register) (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (byteState base index s physical value).regs.get? q = s.regs.get? q := by
  change (Discv5.RISCV64.LinuxRAM.put (patchByte (prepared base index s) physical value) .PC _).regs.get? q = _
  rw [read_put_other _ _ _ _ notPC]
  exact prepared_read_other _ _ _ _ notNext

theorem byteState_pc (base : Address) (index : Fin 18) (s : Machine) (physical : Address) (value : BitVec 8) :
    (byteState base index s physical value).regs.get? .PC = some (sequentialTarget base index) := read_put _ .PC _

/-- A continuing iteration fetches the branch, continuation bit, and byte store. -/
theorem Frame.continued_store_prefix {p : Placement} {s t : Machine} {base cursor value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (more : 128 ≤ value.toNat)
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (inside : output.Contains cursor) :
    let one := advanceOnly base 5 t
    let two := writeAdvanced base 6 one .x10 (value ||| 128#64)
    let three := byteState base 7 two (p.physical cursor) ((value ||| 128#64).truncate 8)
    Replay base t [siteAt 5, siteAt 6, siteAt 7] three ∧ Frame p output s three ∧
      three.regs.get? .PC = some (sitePC base 8) ∧ three.regs.get? .x12 = some value ∧
      three.regs.get? .x13 = some cursor ∧ three.regs.get? .x14 = some 128#64 := by
  dsimp only
  let one := advanceOnly base 5 t
  let two := writeAdvanced base 6 one .x10 (value ||| 128#64)
  let three := byteState base 7 two (p.physical cursor) ((value ||| 128#64).truncate 8)
  have vq : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), atValue]
  have tq : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x14 = some 128#64 := by
    rw [prepared_read_other _ _ _ _ (by decide), atThreshold]
  have branch := frame.branch boundary valid loaded even pc value vq tq
  have notLast : ¬ value.toNat < 128 := by omega
  have first : Replay base t [siteAt 5] one ∧ Frame p output s one := by
    simpa [notLast, one, advanceOnly] using branch
  have pc6 : one.regs.get? .PC = some (sitePC base 6) := by
    have h := advanceOnly_pc base 5 t
    simpa [one, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have v6 : (Libp2p.VarintPut.RISCV64.prepared base 6 one).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), advanceOnly_read _ _ _ _ (by decide) (by decide), atValue]
  obtain ⟨r6, f6⟩ := first.2.continue_byte boundary valid loaded even pc6 value v6
  have pc7 : two.regs.get? .PC = some (sitePC base 7) := by
    have h := writeAdvanced_pc base 6 one .x10 (value ||| 128#64)
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have cursor7 : (Libp2p.VarintPut.RISCV64.prepared base 7 two).regs.get? .x13 = some cursor := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceOnly_read _ _ _ _ (by decide) (by decide), atCursor]
  have x10 : (Libp2p.VarintPut.RISCV64.prepared base 7 two).regs.get? .x10 = some (value ||| 128#64) := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have read := read_x10 _ _ x10
  obtain ⟨r7, f7⟩ := f6.store_continued boundary valid loaded even pc7 cursor7 read inside
  have pc8 : three.regs.get? .PC = some (sitePC base 8) := by
    have h := byteState_pc base 7 two (p.physical cursor) ((value ||| 128#64).truncate 8)
    simpa [three, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have v8 : three.regs.get? .x12 = some value := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceOnly_read _ _ _ _ (by decide) (by decide), atValue]
  have cursor8 : three.regs.get? .x13 = some cursor := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceOnly_read _ _ _ _ (by decide) (by decide), atCursor]
  have thresh8 : three.regs.get? .x14 = some 128#64 := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceOnly_read _ _ _ _ (by decide) (by decide), atThreshold]
  exact ⟨first.1.trans (r6.trans r7), f7, pc8, v8, cursor8, thresh8⟩

def jumpState (base : Address) (s : Machine) : Machine :=
  put (put (prepared base 10 s) .nextPC (sitePC base 5)) .PC (sitePC base 5)

theorem jumpState_read (base : Address) (s : Machine) (q : Register)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (jumpState base s).regs.get? q = s.regs.get? q := by
  change (Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put (prepared base 10 s) .nextPC _) .PC _).regs.get? q = _
  rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext,
    prepared_read_other _ _ _ _ notNext]

theorem jumpState_pc (base : Address) (s : Machine) :
    (jumpState base s).regs.get? .PC = some (sitePC base 5) := read_put _ .PC _

/-- A continuation advances the cursor, shifts the value, and jumps back. -/
theorem Frame.continued_suffix {p : Placement} {s t : Machine} {base cursor value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 8))
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) :
    let one := writeAdvanced base 8 t .x13 (cursor + 1#64)
    let two := writeAdvanced base 9 one .x12 (value >>> 7)
    let three := jumpState base two
    Replay base t [siteAt 8, siteAt 9, siteAt 10] three ∧ Frame p output s three ∧
      three.regs.get? .PC = some (sitePC base 5) ∧ three.regs.get? .x12 = some (value >>> 7) ∧
      three.regs.get? .x13 = some (cursor + 1#64) ∧ three.regs.get? .x14 = some 128#64 ∧
      three.mem = t.mem := by
  dsimp only
  let one := writeAdvanced base 8 t .x13 (cursor + 1#64)
  let two := writeAdvanced base 9 one .x12 (value >>> 7)
  let three := jumpState base two
  have cursorQ : (Libp2p.VarintPut.RISCV64.prepared base 8 t).regs.get? .x13 = some cursor := by
    rw [prepared_read_other _ _ _ _ (by decide), atCursor]
  obtain ⟨r8, f8⟩ := frame.increment_continued boundary valid loaded even pc cursor cursorQ
  have pc9 : one.regs.get? .PC = some (sitePC base 9) := by
    have h := writeAdvanced_pc base 8 t .x13 (cursor + 1#64)
    simpa [one, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have valueQ : (Libp2p.VarintPut.RISCV64.prepared base 9 one).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atValue]
  obtain ⟨r9, f9⟩ := f8.shift boundary valid loaded even pc9 value valueQ
  have pc10 : two.regs.get? .PC = some (sitePC base 10) := by
    have h := writeAdvanced_pc base 9 one .x12 (value >>> 7)
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  obtain ⟨r10, f10⟩ := f9.loop_jump boundary valid loaded even pc10
  have pc5 : three.regs.get? .PC = some (sitePC base 5) := jumpState_pc _ _
  have value5 : three.regs.get? .x12 = some (value >>> 7) := by
    rw [jumpState_read _ _ _ (by decide) (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have cursor5 : three.regs.get? .x13 = some (cursor + 1#64) := by
    rw [jumpState_read _ _ _ (by decide) (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have threshold5 : three.regs.get? .x14 = some 128#64 := by
    rw [jumpState_read _ _ _ (by decide) (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atThreshold]
  exact ⟨r8.trans (r9.trans r10), f10, pc5, value5, cursor5, threshold5, rfl⟩

/-- One complete continuing iteration stores one byte and returns to the loop head. -/
theorem Frame.continued_iteration {p : Placement} {s t : Machine} {base cursor value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (more : 128 ≤ value.toNat)
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (inside : output.Contains cursor) :
    ∃ final, Replay base t [siteAt 5, siteAt 6, siteAt 7, siteAt 8, siteAt 9, siteAt 10] final ∧
      Frame p output s final ∧ final.regs.get? .PC = some (sitePC base 5) ∧
      final.regs.get? .x12 = some (value >>> 7) ∧ final.regs.get? .x13 = some (cursor + 1#64) ∧
      final.regs.get? .x14 = some 128#64 ∧
      final.mem = (patchByte t (p.physical cursor) ((value ||| 128#64).truncate 8)).mem := by
  let one := advanceOnly base 5 t
  let two := writeAdvanced base 6 one .x10 (value ||| 128#64)
  let three := byteState base 7 two (p.physical cursor) ((value ||| 128#64).truncate 8)
  obtain ⟨r1, f1, pc1, v1, c1, t1⟩ := frame.continued_store_prefix boundary valid loaded even pc more
    atValue atCursor atThreshold inside
  obtain ⟨r2, f2, pc2, v2, c2, t2, mem2⟩ := f1.continued_suffix boundary valid loaded even pc1 v1 c1 t1
  refine ⟨_, r1.trans r2, f2, pc2, v2, c2, t2, ?_⟩
  exact mem2

end Libp2p.VarintPut.RISCV64
