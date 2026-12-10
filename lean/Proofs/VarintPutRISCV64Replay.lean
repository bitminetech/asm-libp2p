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

end Libp2p.VarintPut.RISCV64
