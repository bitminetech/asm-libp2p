import Proofs.NoiseNonceRISCV64Fetch
import Models.NoiseNonceRISCV64Boundary

noncomputable section

namespace Libp2p.NoiseNonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Machine Encoding Site DecodeProfile Observation patchByte patchWord
  OrdinaryWordWrite encodingAt expand executeScalar executeLeaf retireDecoded granulesAt)

open Libp2p.VarintLength.RISCV64 (Stable Frame input_vmem_from_RAM output_vmem_from_RAM virtualWordWrite address_offset)

theorem output_high_vmem {s : Machine} {address physical word : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x11 = some (address - 8)) :
    (vmem_write (.Regidx 11#5) 8#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have read : (rX_bits (.Regidx 11#5)).run s = .ok (address - 8) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 (address - 8) pointer]
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes, BitVec.sub_add_cancel,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem framePatchWord {p : Placement} {s t : Machine} {base : Address}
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
  unfold patchWord
  exact go (List.range 8) (by intro i member; simpa using member) t frame

theorem frameImage {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (loaded : ImageMapped (p.view s) base) :
    ImageMapped (p.view t) base := by
  intro i inside
  rw [frame.view_outside _ (fun b loan => boundary.separateCode b loan i inside)]
  exact loaded i inside

theorem frameGrants {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (index : Fin 7) :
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

theorem framePrepared {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (base : Address) (index : Fin 7) :
    Frame p output s (prepared base index t) :=
  frame.put .nextPC _ rfl

theorem framePreparedGrant {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (index : Fin 7) (a : Address) (inside : Span output a 8)
    (aligned : a.toNat % 8 = 0) :
    OrdinaryWordWrite (prepared base index t) a (p.physical a) :=
  boundary.write _ (framePrepared frame base index).stable a inside aligned

/-- Fetched input load from the stable ordinary-RAM boundary. -/
theorem frameLoad {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 0)) (aligned : address.toNat % 8 = 0)
    (loan : ∃ r ∈ inputs, Span r address 8)
    (pointer : (prepared base 0 t).regs.get? .x10 = some address) :
    Replay base t [observe base (siteAt 0) t] (writeAdvanced base 0 t .x5 (mappedBytes (p.view t) address 8)) ∧
    Frame p output s (writeAdvanced base 0 t .x5 (mappedBytes (p.view t) address 8)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frameGrants boundary frame valid 0
  have stable := (framePrepared frame base 0).stable
  obtain ⟨status, mode, atStatus, mp, user, translateMode⟩ := boundary.dataProfile _ stable
  have read := (boundary.read _ stable address loan aligned).ordinary
  change OrdinaryRead (p.view t) (prepared base 0 t) address 8 (.Load .Data) at read
  have unmasked := boundary.readUnmasked _ stable address loan
  have loadedQ := input_vmem_from_RAM status mode atStatus mp user translateMode read aligned pointer unmasked
  exact ⟨load_fetched _ (frameImage boundary frame loaded) even ⟨comp, landing⟩ pc word lower higher loadedQ,
    ((framePrepared frame base 0).put .x5 _ rfl).put .PC _ rfl⟩

theorem frameZero {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) :
    Replay base t [observe base (siteAt 5) t] (writeAdvanced base 5 t .x10 0#64) ∧
    Frame p output s (writeAdvanced base 5 t .x10 0#64) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frameGrants boundary frame valid 5
  exact ⟨zero_fetched (frameImage boundary frame loaded) even ⟨comp, landing⟩ pc word lower higher,
    ((framePrepared frame base 5).put .x10 _ rfl).put .PC _ rfl⟩

theorem frameStoreLow {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : Address)
    (pc : t.regs.get? .PC = some (sitePC base 2)) (known : t.regs.get? .x6 = some value)
    (aligned : address.toNat % 8 = 0) (inside : Span output address 8)
    (pointer : (prepared base 2 t).regs.get? .x11 = some address) :
    Replay base t [observe base (siteAt 2) t]
      (put (patchWord (prepared base 2 t) (p.physical address) value) .PC (sequentialTarget base 2)) ∧
    Frame p output s
      (put (patchWord (prepared base 2 t) (p.physical address) value) .PC (sequentialTarget base 2)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frameGrants boundary frame valid 2
  have grant := framePreparedGrant boundary frame 2 address inside aligned
  have writes := output_vmem_from_RAM (word := value) grant aligned pointer
  have next : (patchWord (prepared base 2 t) (p.physical address) value).regs.get? .nextPC =
      some (sequentialTarget base 2) := by
    simpa [patchWord, patchByte, prepared] using read_put t .nextPC (sequentialTarget base 2)
  exact ⟨storeLow_fetched value (frameImage boundary frame loaded) even ⟨comp, landing⟩ pc known
    word lower higher writes next, (framePatchWord boundary (framePrepared frame base 2) address value inside).put .PC _ rfl⟩

theorem frameStoreHigh {p : Placement} {s t : Machine} {base address : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (value : Address)
    (pc : t.regs.get? .PC = some (sitePC base 4)) (known : t.regs.get? .x5 = some value)
    (aligned : address.toNat % 8 = 0) (inside : Span output address 8)
    (pointer : (prepared base 4 t).regs.get? .x11 = some (address - 8)) :
    Replay base t [observe base (siteAt 4) t]
      (put (patchWord (prepared base 4 t) (p.physical address) value) .PC (sequentialTarget base 4)) ∧
    Frame p output s
      (put (patchWord (prepared base 4 t) (p.physical address) value) .PC (sequentialTarget base 4)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frameGrants boundary frame valid 4
  have grant := framePreparedGrant boundary frame 4 address inside aligned
  have writes := output_high_vmem (word := value) grant aligned pointer
  have next : (patchWord (prepared base 4 t) (p.physical address) value).regs.get? .nextPC =
      some (sequentialTarget base 4) := by
    simpa [patchWord, patchByte, prepared] using read_put t .nextPC (sequentialTarget base 4)
  exact ⟨storeHigh_fetched value (frameImage boundary frame loaded) even ⟨comp, landing⟩ pc known
    word lower higher writes next, (framePatchWord boundary (framePrepared frame base 4) address value inside).put .PC _ rfl⟩

theorem frameReturn {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0) (target : Address)
    (pc : t.regs.get? .PC = some (sitePC base 6)) (link : t.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    Replay base t [observe base (siteAt 6) t] (put (put (prepared base 6 t) .nextPC target) .PC target) ∧
    Frame p output s (put (put (prepared base 6 t) .nextPC target) .PC target) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨compQ, landingQ⟩ := boundary.profile _ (framePrepared frame base 6).stable
  obtain ⟨word, lower, higher⟩ := frameGrants boundary frame valid 6
  exact ⟨return_fetched target (frameImage boundary frame loaded) even ⟨comp, landing⟩ ⟨compQ, landingQ⟩
    pc link aligned word lower higher, ((framePrepared frame base 6).put .nextPC _ rfl).put .PC _ rfl⟩


theorem frameShiftLeft {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (value : Address) (pc : t.regs.get? .PC = some (sitePC base 1))
    (known : t.regs.get? .x5 = some value) :
    Replay base t [observe base (siteAt 1) t] (writeAdvanced base 1 t .x6 (lowWord value)) ∧
    Frame p output s (writeAdvanced base 1 t .x6 (lowWord value)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frameGrants boundary frame valid 1
  refine ⟨write_step (frameImage boundary frame loaded) even ⟨comp, landing⟩ 1
    pc word lower higher .x6 (lowWord value) (by decide) ?_,
    ((framePrepared frame base 1).put .x6 _ rfl).put .PC _ rfl⟩
  apply execute_shiftLeft
  simpa [prepared, read_put_other] using known

theorem frameShiftRight {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (value : Address) (pc : t.regs.get? .PC = some (sitePC base 3))
    (known : t.regs.get? .x5 = some value) :
    Replay base t [observe base (siteAt 3) t] (writeAdvanced base 3 t .x5 (highWord value)) ∧
    Frame p output s (writeAdvanced base 3 t .x5 (highWord value)) := by
  obtain ⟨comp, landing⟩ := boundary.profile t frame.stable
  obtain ⟨word, lower, higher⟩ := frameGrants boundary frame valid 3
  refine ⟨write_step (frameImage boundary frame loaded) even ⟨comp, landing⟩ 3
    pc word lower higher .x5 (highWord value) (by decide) ?_,
    ((framePrepared frame base 3).put .x5 _ rfl).put .PC _ rfl⟩
  apply execute_shiftRight
  simpa [prepared, read_put_other] using known

end Libp2p.NoiseNonce.RISCV64
