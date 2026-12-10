import Proofs.VarintPutRISCV64Fetch
import Proofs.VarintPut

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

def takenState (base : Address) (s : Machine) : Machine :=
  put (put (prepared base 5 s) .nextPC (sitePC base 11)) .PC (sitePC base 11)

theorem takenState_read (base : Address) (s : Machine) (q : Register)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (takenState base s).regs.get? q = s.regs.get? q := by
  change (Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put (prepared base 5 s) .nextPC _) .PC _).regs.get? q = _
  rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext,
    prepared_read_other _ _ _ _ notNext]

theorem takenState_pc (base : Address) (s : Machine) :
    (takenState base s).regs.get? .PC = some (sitePC base 11) := read_put _ .PC _

/-- The terminal branch and byte store write the last reference byte. -/
theorem Frame.terminal_store_prefix {p : Placement} {s t : Machine} {base cursor value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (last : value.toNat < 128)
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (inside : output.Contains cursor) :
    let one := takenState base t
    let two := byteState base 11 one (p.physical cursor) (value.truncate 8)
    Replay base t [siteAt 5, siteAt 11] two ∧ Frame p output s two ∧
      two.regs.get? .PC = some (sitePC base 12) ∧ two.regs.get? .x13 = some cursor ∧
      two.mem = (patchByte t (p.physical cursor) (value.truncate 8)).mem := by
  dsimp only
  let one := takenState base t
  let two := byteState base 11 one (p.physical cursor) (value.truncate 8)
  have vq : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), atValue]
  have tq : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x14 = some 128#64 := by
    rw [prepared_read_other _ _ _ _ (by decide), atThreshold]
  have branch := frame.branch boundary valid loaded even pc value vq tq
  have first : Replay base t [siteAt 5] one ∧ Frame p output s one := by
    simpa [last, one, takenState] using branch
  have pc11 : one.regs.get? .PC = some (sitePC base 11) := takenState_pc _ _
  have cursor11 : (Libp2p.VarintPut.RISCV64.prepared base 11 one).regs.get? .x13 = some cursor := by
    rw [prepared_read_other _ _ _ _ (by decide), takenState_read _ _ _ (by decide) (by decide), atCursor]
  have v11 : (Libp2p.VarintPut.RISCV64.prepared base 11 one).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), takenState_read _ _ _ (by decide) (by decide), atValue]
  obtain ⟨r11, f11⟩ := first.2.store_terminal boundary valid loaded even pc11 cursor11 (read_x12 _ _ v11) inside
  have pc12 : two.regs.get? .PC = some (sitePC base 12) := by
    have h := byteState_pc base 11 one (p.physical cursor) (value.truncate 8)
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have cursor12 : two.regs.get? .x13 = some cursor := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide), takenState_read _ _ _ (by decide) (by decide), atCursor]
  exact ⟨first.1.trans r11, f11, pc12, cursor12, rfl⟩

def wordState (base : Address) (index : Fin 18) (s : Machine) (physical value : Address) : Machine :=
  put (patchWord (prepared base index s) physical value) .PC (sequentialTarget base index)

theorem wordState_read (base : Address) (index : Fin 18) (s : Machine) (physical value : Address)
    (q : Register) (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (wordState base index s physical value).regs.get? q = s.regs.get? q := by
  change (Discv5.RISCV64.LinuxRAM.put (patchWord (prepared base index s) physical value) .PC _).regs.get? q = _
  rw [read_put_other _ _ _ _ notPC, patchWord_regs, prepared_read_other _ _ _ _ notNext]

theorem wordState_pc (base : Address) (index : Fin 18) (s : Machine) (physical value : Address) :
    (wordState base index s physical value).regs.get? .PC = some (sequentialTarget base index) := read_put _ .PC _

def returnState (base : Address) (s : Machine) (target : Address) : Machine :=
  put (put (prepared base 17 s) .nextPC target) .PC target

theorem returnState_read (base : Address) (s : Machine) (target : Address) (q : Register)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (returnState base s target).regs.get? q = s.regs.get? q := by
  change (Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put (prepared base 17 s) .nextPC _) .PC _).regs.get? q = _
  rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext, prepared_read_other _ _ _ _ notNext]

theorem returnState_pc (base : Address) (s : Machine) (target : Address) :
    (returnState base s target).regs.get? .PC = some target := read_put _ .PC _

/-- Complete the terminal path, write the length, and return to the caller. -/
theorem Frame.terminal_suffix {p : Placement} {s t : Machine} {base cursor out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 12)) (atCursor : t.regs.get? .x13 = some cursor)
    (atOut : t.regs.get? .x11 = some out) (atLink : t.regs.get? .x1 = some target)
    (inside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1) :
    ∃ final, Replay base t [siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17] final ∧
      Frame p output s final ∧ final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (Libp2p.VarintPut.RISCV64.patchWord t (p.physical out) (cursor + 1#64 - out - 8#64)).mem := by
  let length := cursor + 1#64 - out - 8#64
  let one := writeAdvanced base 12 t .x13 (cursor + 1#64)
  let two := writeAdvanced base 13 one .x13 (cursor + 1#64 - out)
  let three := writeAdvanced base 14 two .x13 length
  let four := wordState base 15 three (p.physical out) length
  let five := writeAdvanced base 16 four .x10 0#64
  let six := returnState base five target
  have c12 : (Libp2p.VarintPut.RISCV64.prepared base 12 t).regs.get? .x13 = some cursor := by
    rw [prepared_read_other _ _ _ _ (by decide), atCursor]
  obtain ⟨r12, f12⟩ := frame.increment_terminal boundary valid loaded even pc cursor c12
  have pc13 : one.regs.get? .PC = some (sitePC base 13) := by
    have h := writeAdvanced_pc base 12 t .x13 (cursor + 1#64)
    simpa [one, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have c13 : (Libp2p.VarintPut.RISCV64.prepared base 13 one).regs.get? .x13 = some (cursor + 1#64) := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have o13 : (Libp2p.VarintPut.RISCV64.prepared base 13 one).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atOut]
  obtain ⟨r13, f13⟩ := f12.subtract boundary valid loaded even pc13 (cursor + 1#64) out c13 o13
  have pc14 : two.regs.get? .PC = some (sitePC base 14) := by
    have h := writeAdvanced_pc base 13 one .x13 (cursor + 1#64 - out)
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have c14 : (Libp2p.VarintPut.RISCV64.prepared base 14 two).regs.get? .x13 = some (cursor + 1#64 - out) := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  obtain ⟨r14, f14⟩ := f13.subtract_prefix boundary valid loaded even pc14 (cursor + 1#64 - out) c14
  have pc15 : three.regs.get? .PC = some (sitePC base 15) := by
    have h := writeAdvanced_pc base 14 two .x13 length
    simpa [three, length, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have o15 : (Libp2p.VarintPut.RISCV64.prepared base 15 three).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atOut]
  have c15 : (Libp2p.VarintPut.RISCV64.prepared base 15 three).regs.get? .x13 = some length := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  obtain ⟨r15, f15⟩ := f14.store_length boundary valid loaded even pc15 o15 c15 inside alignedOut
  have pc16 : four.regs.get? .PC = some (sitePC base 16) := by
    have h := wordState_pc base 15 three (p.physical out) length
    simpa [four, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  obtain ⟨r16, f16⟩ := f15.zero boundary valid loaded even pc16
  have pc17 : five.regs.get? .PC = some (sitePC base 17) := by
    have h := writeAdvanced_pc base 16 four .x10 0#64
    simpa [five, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have link17 : five.regs.get? .x1 = some target := by
    rw [writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), wordState_read _ _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atLink]
  obtain ⟨r17, f17⟩ := f16.return_ boundary valid loaded even target pc17 link17 alignedReturn
  have status : six.regs.get? .x10 = some 0#64 := by
    rw [returnState_read _ _ _ _ (by decide) (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  exact ⟨six, r12.trans (r13.trans (r14.trans (r15.trans (r16.trans r17)))), f17,
    returnState_pc _ _ _, status, rfl⟩

/-- The terminal iteration writes its byte and length, then returns. -/
theorem Frame.terminal_iteration {p : Placement} {s t : Machine} {base cursor out value target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (last : value.toNat < 128)
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (atOut : t.regs.get? .x11 = some out)
    (atLink : t.regs.get? .x1 = some target) (byteInside : output.Contains cursor)
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1) :
    ∃ final, Replay base t [siteAt 5, siteAt 11, siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17] final ∧
      Frame p output s final ∧ final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (Libp2p.VarintPut.RISCV64.patchWord (patchByte t (p.physical cursor) (value.truncate 8))
        (p.physical out) (cursor + 1#64 - out - 8#64)).mem := by
  let one := takenState base t
  let two := byteState base 11 one (p.physical cursor) (value.truncate 8)
  obtain ⟨r1, f1, pc1, c1, mem1⟩ := frame.terminal_store_prefix boundary valid loaded even pc last
    atValue atCursor atThreshold byteInside
  have out2 : two.regs.get? .x11 = some out := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide), takenState_read _ _ _ (by decide) (by decide), atOut]
  have link2 : two.regs.get? .x1 = some target := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide), takenState_read _ _ _ (by decide) (by decide), atLink]
  obtain ⟨final, r2, f2, pc2, status, mem2⟩ :=
    f1.terminal_suffix boundary valid loaded even pc1 c1 out2 link2 lengthInside alignedOut alignedReturn
  refine ⟨final, r1.trans r2, f2, pc2, status, ?_⟩
  rw [mem2]
  exact patchWord_mem_congr _ _ _ _ mem1

/-- Apply encoded bytes to the physical backing of successive virtual addresses. -/
def patchBytes (p : Placement) (s : Machine) (address : Address) : List (BitVec 8) → Machine
  | [] => s
  | byte :: rest => patchBytes p (patchByte s (p.physical address) byte) (address + 1#64) rest

theorem patchBytes_mem_congr (p : Placement) (a b : Machine) (address : Address)
    (bytes : List (BitVec 8)) (same : a.mem = b.mem) :
    (patchBytes p a address bytes).mem = (patchBytes p b address bytes).mem := by
  induction bytes generalizing a b address with
  | nil => exact same
  | cons head tail ih =>
    apply ih
    change a.mem.insert _ _ = b.mem.insert _ _
    rw [same]

/-- Changing registers does not affect the reference patch sequence. -/
theorem patchOutput_mem_congr (p : Placement) (a b : Machine) (address out length : Address)
    (bytes : List (BitVec 8)) (same : a.mem = b.mem) :
    (patchWord (patchBytes p a address bytes) (p.physical out) length).mem =
      (patchWord (patchBytes p b address bytes) (p.physical out) length).mem :=
  patchWord_mem_congr _ _ _ _ (patchBytes_mem_congr p a b address bytes same)

set_option maxHeartbeats 4000000 in
/-- Any bounded loop invocation retires to the caller with the machine-byte recurrence. -/
theorem Frame.loop (fuel : Nat) {p : Placement} {s t : Machine} {base cursor out value target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5))
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (atOut : t.regs.get? .x11 = some out)
    (atLink : t.regs.get? .x1 = some target)
    (enough : (value >>> (7 * fuel)).toNat < 128)
    (bytesInside : ∀ i, i ≤ fuel → output.Contains (cursor + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1) :
    let bytes := Libp2p.VarintPut.machineBytes (fuel + 1) value
    ∃ trace final, trace.length ≤ 6 * fuel + 8 ∧ Replay base t trace final ∧
      Frame p output s final ∧ final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (Libp2p.VarintPut.RISCV64.patchWord (patchBytes p t cursor bytes) (p.physical out)
        (cursor + BitVec.ofNat 64 bytes.length - out - 8#64)).mem := by
  induction fuel generalizing t cursor value with
  | zero =>
    have last : value.toNat < 128 := by simpa using enough
    have inside : output.Contains cursor := by simpa using bytesInside 0 (by omega)
    obtain ⟨final, run, framed, ret, status, mem⟩ := frame.terminal_iteration boundary valid loaded even pc last
      atValue atCursor atThreshold atOut atLink inside lengthInside alignedOut alignedReturn
    refine ⟨_, final, by simp, run, framed, ret, status, ?_⟩
    simpa [Libp2p.VarintPut.machineBytes, last, patchBytes] using mem
  | succ fuel ih =>
    by_cases last : value.toNat < 128
    · have inside : output.Contains cursor := by simpa using bytesInside 0 (by omega)
      obtain ⟨final, run, framed, ret, status, mem⟩ := frame.terminal_iteration boundary valid loaded even pc last
        atValue atCursor atThreshold atOut atLink inside lengthInside alignedOut alignedReturn
      refine ⟨_, final, by simp, run, framed, ret, status, ?_⟩
      simpa [Libp2p.VarintPut.machineBytes, last, patchBytes] using mem
    · have more : 128 ≤ value.toNat := by omega
      have inside : output.Contains cursor := by simpa using bytesInside 0 (by omega)
      obtain ⟨mid, first, framed, pc', value', cursor', threshold', mem⟩ :=
        frame.continued_iteration boundary valid loaded even pc more atValue atCursor atThreshold inside
      have out' : mid.regs.get? .x11 = some out := by
        rw [framed.stable.1.registers .x11 rfl, ← frame.stable.1.registers .x11 rfl, atOut]
      have link' : mid.regs.get? .x1 = some target := by
        rw [framed.stable.1.registers .x1 rfl, ← frame.stable.1.registers .x1 rfl, atLink]
      have enough' : ((value >>> 7) >>> (7 * fuel)).toNat < 128 := by
        rw [← BitVec.shiftRight_add]
        simpa [Nat.mul_succ, Nat.add_comm] using enough
      have inside' : ∀ i, i ≤ fuel → output.Contains (cursor + 1#64 + BitVec.ofNat 64 i) := by
        intro i hi
        have h := bytesInside (i + 1) (by omega)
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        simpa [Nat.add_comm] using h
      obtain ⟨tail, final, bound, rest, framed', ret, status, result⟩ :=
        ih framed pc' value' cursor' threshold' out' link' enough' inside'
      refine ⟨[siteAt 5, siteAt 6, siteAt 7, siteAt 8, siteAt 9, siteAt 10] ++ tail,
        final, by simp; omega, first.trans rest, framed', ret, status, ?_⟩
      rw [result]
      have bytesEq : Libp2p.VarintPut.machineBytes (fuel + 1 + 1) value =
          ((value ||| 128#64).truncate 8) :: Libp2p.VarintPut.machineBytes (fuel + 1) (value >>> 7) := by
        simp only [Libp2p.VarintPut.machineBytes, last, if_false]
        rfl
      rw [bytesEq]
      simp only [List.length_cons, patchBytes]
      have count (n : Nat) : cursor + BitVec.ofNat 64 (n + 1) = cursor + 1#64 + BitVec.ofNat 64 n := by
        simp only [BitVec.ofNat_add]
        rw [BitVec.add_comm (BitVec.ofNat 64 n), ← BitVec.add_assoc]
      rw [count (Libp2p.VarintPut.machineBytes (fuel + 1) (value >>> 7)).length]
      simpa only [BitVec.add_zero] using patchOutput_mem_congr p mid (patchByte t (p.physical cursor) ((value ||| 128#64).truncate 8))
        (cursor + 1#64) out
        (cursor + 1#64 + BitVec.ofNat 64 (Libp2p.VarintPut.machineBytes (fuel + 1) (value >>> 7)).length - out - 8#64)
        (Libp2p.VarintPut.machineBytes (fuel + 1) (value >>> 7)) mem

private theorem encoded_length_address (output length : BitVec 64) :
    output + 8#64 + length - output - 8#64 = length := by
  rw [BitVec.sub_sub, BitVec.add_comm (output + 8#64) length, BitVec.add_sub_cancel]

set_option maxHeartbeats 4000000 in
/-- Full fetched RISC-V invocation refines the pinned EthLib encoding. -/
theorem actual_execution_reference {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (link : s.regs.get? .x1 = some target) (readable : ∃ r ∈ inputs, Span r input 8)
    (inAligned : input.toNat % 8 = 0) (first : Span output (out + 8#64) 8)
    (firstAligned : (out + 8#64).toNat % 8 = 0) (second : Span output (out + 16#64) 8)
    (secondAligned : (out + 16#64).toNat % 8 = 0)
    (byteInside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1) :
    let value := UInt64.ofBitVec (mappedBytes (p.view s) input 8)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
    ∃ trace final, trace.length ≤ 67 ∧ Replay base s trace final ∧ Frame p output s final ∧
      final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord (patchBytes p cleared (out + 8#64) bytes) (p.physical out)
        (BitVec.ofNat 64 bytes.length)).mem := by
  let v := mappedBytes (p.view (prepared base 0 s)) input 8
  let one := writeAdvanced base 0 s .x12 v
  let two := clearState base 1 one (p.physical (out + 8#64))
  let three := clearState base 2 two (p.physical (out + 16#64))
  let four := writeAdvanced base 3 three .x13 (out + 8#64)
  let five := writeAdvanced base 4 four .x14 128#64
  let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
  obtain ⟨setup, framed, atPC, atValue, atCursor, atThreshold, atOut⟩ :=
    Frame.setup boundary valid loaded even pc inPtr outPtr readable inAligned first firstAligned second secondAligned
  have atLink : five.regs.get? .x1 = some target := by
    rw [framed.stable.1.registers .x1 rfl, link]
  have enough : (v >>> (7 * 9)).toNat < 128 := Libp2p.VarintPut.terminal_after_nine_shifts v
  obtain ⟨tail, final, bound, rest, frame', ret, status, result⟩ :=
    framed.loop 9 boundary valid loaded even atPC atValue atCursor atThreshold atOut atLink enough
      byteInside lengthInside alignedOut alignedReturn
  refine ⟨[siteAt 0, siteAt 1, siteAt 2, siteAt 3, siteAt 4] ++ tail, final,
    by simp; omega, setup.trans rest, frame', ret, status, ?_⟩
  rw [result]
  have bytes : Libp2p.VarintPut.machineBytes 10 v =
      (Libp2p.VarintPut.reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8))).map UInt8.toBitVec := by
    simpa [v, prepared, put, Placement.view] using Libp2p.VarintPut.machineBytes_eq_reference (UInt64.ofBitVec v)
  rw [bytes, encoded_length_address]
  apply patchOutput_mem_congr
  rfl

/-- A replay ends at its first visit to the caller's return PC. -/
inductive FirstReturn (base stop : Address) : Machine → List Site → Machine → Prop
  | done (state : Machine) (returned : state.regs.get? .PC = some stop) : FirstReturn base stop state [] state
  | next {before after final : Machine} {tail : List Site} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : FirstReturn base stop after tail final) : FirstReturn base stop before (site :: tail) final

theorem Replay.toFirstReturn {base stop : Address} {s t : Machine} {trace : List Site}
    (run : Replay base s trace t) (returned : t.regs.get? .PC = some stop)
    (outside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop) :
    FirstReturn base stop s trace t := by
  induction run with
  | done state => exact .done state returned
  | next site member atPC fetched decoded retired rest ih =>
    apply FirstReturn.next site ?_ member atPC fetched decoded retired (ih returned)
    rw [atPC]
    intro hit
    exact outside site member (Option.some.inj hit)

/-- Full RISC-V refinement with a first-return trace in the reachable submodel. -/
theorem actual_trace_reference {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (link : s.regs.get? .x1 = some target) (readable : ∃ r ∈ inputs, Span r input 8)
    (inAligned : input.toNat % 8 = 0) (first : Span output (out + 8#64) 8)
    (firstAligned : (out + 8#64).toNat % 8 = 0) (second : Span output (out + 16#64) 8)
    (secondAligned : (out + 16#64).toNat % 8 = 0)
    (byteInside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1)
    (returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target) :
    let value := UInt64.ofBitVec (mappedBytes (p.view s) input 8)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
    ∃ trace final, trace.length ≤ 67 ∧ FirstReturn base target s trace final ∧ Frame p output s final ∧
      final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord (patchBytes p cleared (out + 8#64) bytes) (p.physical out)
        (BitVec.ofNat 64 bytes.length)).mem := by
  obtain ⟨trace, final, bound, replay, framed, ret, status, mem⟩ :=
    actual_execution_reference boundary valid loaded even pc inPtr outPtr link readable inAligned first firstAligned
      second secondAligned byteInside lengthInside alignedOut alignedReturn
  exact ⟨trace, final, bound, replay.toFirstReturn ret returnOutside, framed, ret, status, mem⟩

end Libp2p.VarintPut.RISCV64
