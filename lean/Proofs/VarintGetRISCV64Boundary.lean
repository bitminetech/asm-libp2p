import Proofs.VarintGetRISCV64Retirement
import Models.RISCV64Placement
import Proofs.RISCV64LinuxRAMData

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintPut.RISCV64 (OrdinaryWordWrite patchWord patchByte patchWord_regs virtualWordWrite)

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x10 | .x11 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def DataProfile (s : Machine) : Prop :=
  ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    s.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run s = .ok mode s

def outputAddress (output : Address) (part : Bool) : Address :=
  if part then output + 8 else output

/-- Linux user-mode ordinary RAM grants, stable across the getter's register updates
    and stores to borrower-owned physical RAM. -/
structure Boundary (p : Placement) (s : Machine)
    (base source extent output stop : Address) (stagedLength : Nat) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ i : Index, sitePC base i ≠ stop
  sourceAligned : source.toNat % 8 = 0
  sourceValid : (⟨source, stagedLength⟩ : Region).Valid
  extAligned : extent.toNat % 8 = 0
  extSecondAligned : (extent + 8#64).toNat % 8 = 0
  outAligned : ∀ second, (outputAddress output second).toNat % 8 = 0
  profile : ∀ t, Stable p s t → Compressed t ∧ LandingOff t ∧ DataProfile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  extentRead : ∀ t, Stable p s t → ∀ a, a = extent ∨ a = extent + 8#64 →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  sourceRead : ∀ t, Stable p s t → ∀ i < stagedLength,
    let a := source + BitVec.ofNat 64 i
    ReadAt (p.view t) t a (p.physical a) 1 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a,
    a = extent ∨ a = extent + 8#64 ∨ (∃ i < stagedLength, a = source + BitVec.ofNat 64 i) →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  write : ∀ t, Stable p s t → ∀ second,
    OrdinaryWordWrite t (outputAddress output second) (p.physical (outputAddress output second))
  contiguous : ∀ second i, i < 8 →
    p.physical (outputAddress output second + BitVec.ofNat 64 i) =
      p.physical (outputAddress output second) + BitVec.ofNat 64 i
  ordinaryOutput : ∀ second i, i < 8 → p.ordinary (p.physical (outputAddress output second) + BitVec.ofNat 64 i)
  separateCode : ∀ i < image.length, ∀ second j, j < 8 →
    p.physical (base + BitVec.ofNat 64 i) ≠ p.physical (outputAddress output second) + BitVec.ofNat 64 j
  separateExtent : ∀ i < 16, ∀ second j, j < 8 →
    p.physical (extent + BitVec.ofNat 64 i) ≠ p.physical (outputAddress output second) + BitVec.ofNat 64 j
  separateSource : ∀ i < stagedLength, ∀ second j, j < 8 →
    p.physical (source + BitVec.ofNat 64 i) ≠ p.physical (outputAddress output second) + BitVec.ofNat 64 j
  distinctWords : ∀ i j, i < 8 → j < 8 →
    p.physical output + BitVec.ofNat 64 i ≠ p.physical (output + 8#64) + BitVec.ofNat 64 j

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨fun r h => (b.registers r h).trans (a.registers r h), b.tags.trans a.tags,
    b.effects.trans a.effects, b.cycles.trans a.cycles, b.choices.trans a.choices⟩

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

theorem Stable.prepare {p : Placement} {s t : Machine} (stable : Stable p s t) (base : Address) (i : Index) :
    Stable p s (prepared base i t) := stable.put .nextPC _ rfl

theorem Stable.registerStep {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Index) (r : Register) (v : RegisterType r) (allowed : volatile r = true) :
    Stable p s (registerStep base i t r v) :=
  ((stable.prepare base i).put r v allowed).put .PC _ rfl

theorem Stable.branchStep {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Index) (target : Address) : Stable p s (branchStep base i t target) :=
  ((stable.prepare base i).put .nextPC _ rfl).put .PC _ rfl

theorem Stable.retireNext {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Index) : Stable p s (retireNext base i t) :=
  (stable.prepare base i).put .PC _ rfl

theorem Stable.site_grants {p : Placement} {s t : Machine} {base source extent output stop : Address}
    {len : Nat} (boundary : Boundary p s base source extent output stop len)
    (stable : Stable p s t) (index : Index) :
    OrdinaryRead (p.view t) t (sitePC base index) 4 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC base index) 2 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC base index + 2#64) 2 (.InstructionFetch ()) := by
  have bounds := site_bounds (siteAt_mem index)
  have word : Span ⟨base, executableExtent⟩ (sitePC base index) 4 :=
    code_span base boundary.codeValid _ 4 bounds.1
  have lower : Span ⟨base, executableExtent⟩ (sitePC base index) 2 :=
    code_span base boundary.codeValid _ 2 (by omega)
  have upper : Span ⟨base, executableExtent⟩ (sitePC base index + 2#64) 2 := by
    change Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 (siteAt index).offset + BitVec.ofNat 64 2) 2
    rw [VarintLength.RISCV64.address_offset]
    exact code_span base boundary.codeValid _ 2 (by omega)
  exact ⟨(boundary.fetch t stable _ 4 (Or.inr rfl) word).ordinary,
    (boundary.fetch t stable _ 2 (Or.inl rfl) lower).ordinary,
    (boundary.fetch t stable _ 2 (Or.inl rfl) upper).ordinary⟩

theorem jump_aligned {base source extent output stop : Address} {p : Placement} {s : Machine}
    {len : Nat} (boundary : Boundary p s base source extent output stop len) (i : Index) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 :=
  VarintLength.RISCV64.aligned_offset base boundary.even _ (site_bounds (siteAt_mem i)).2.1

theorem Stable.patchWord {p : Placement} {s t : Machine} {physical value : Address}
    (stable : Stable p s t) (ordinary : ∀ i < 8, p.ordinary (physical + BitVec.ofNat 64 i)) :
    Stable p s (patchWord t physical value) := by
  unfold VarintPut.RISCV64.patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact stable
  | cons i tail ih =>
    apply ih
    · exact ⟨⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩,
        stable.2.trans (RAMFrame.insert (ordinary i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem Stable.storeStep {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base physical value : Address) (i : Index)
    (ordinary : ∀ j < 8, p.ordinary (physical + BitVec.ofNat 64 j)) :
    Stable p s (storeStep base physical value i t) :=
  ((stable.prepare base i).patchWord ordinary).put .PC _ rfl

theorem memory_image {p : Placement} {s t : Machine} {base : Address}
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base) :
    ImageMapped (p.view t) base := by
  simpa only [ImageMapped, Placement.view, same] using imageHere

theorem vmem_read_address {s : Machine} {rs : regidx} {base offset addr : Address} {n : Nat}
    {value : BitVec (8 * n)} (register : (rX_bits rs).run s = .ok base s)
    (sum : base + offset = addr)
    (unmasked : (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s)
    (data : (vmem_read_addr (.Virtaddr addr) n (.Load .Data) false false false).run s =
      .ok (.Ok value) s) :
    (vmem_read rs offset n (.Load .Data) false false false).run s = .ok (.Ok value) s := by
  have readAddress : (get_transformed_data_addr rs offset (.Load .Data) n).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, register, sum, unmasked]
  simp only [EStateM.run] at readAddress data
  simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, readAddress, data]

theorem vmem_write_address {s : Machine} {rs : regidx} {base offset addr physical word : Address}
    (register : (rX_bits rs).run s = .ok base s) (sum : base + offset = addr)
    (ram : OrdinaryWordWrite s addr physical) (aligned : addr.toNat % 8 = 0) :
    (vmem_write rs offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have writeAddress : (get_transformed_data_addr rs offset (.Store .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, register, sum, ram.unmasked]
  have data := virtualWordWrite ram aligned word
  simp only [EStateM.run] at writeAddress data
  simp [vmem_write, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, writeAddress, data]

end Libp2p.VarintGet.RISCV64
