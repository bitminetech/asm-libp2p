import Proofs.MplexHeaderRISCV64Fetch
import Proofs.VarintPutRISCV64Output

namespace Libp2p.MplexHeader.RISCV64

variable [placement : CallPlacement]

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Machine DecodeProfile address_offset)

def mutable : Register → Bool
  | .x1 | .x2 | .x11 => true
  | r => VarintPut.RISCV64.volatile r

structure Stable (p : Placement) (s t : Machine) : Prop where
  registers : ∀ r, mutable r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ram : RAMFrame p.ordinary s t

omit placement in
theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩

omit placement in
theorem Stable.trans {p : Placement} {s t u : Machine} (first : Stable p s t) (second : Stable p t u) :
    Stable p s u :=
  ⟨fun r keep => (second.registers r keep).trans (first.registers r keep),
    second.tags.trans first.tags, second.effects.trans first.effects,
    second.cycles.trans first.cycles, second.choices.trans first.choices,
    first.ram.trans second.ram⟩

omit placement in
private theorem volatile_le {r : Register} (h : mutable r = false) :
    VarintPut.RISCV64.volatile r = false := by
  cases r <;> simp_all [mutable, VarintPut.RISCV64.volatile]

omit placement in
theorem Stable.fromWriter {p : Placement} {s t : Machine} (writer : VarintPut.RISCV64.Stable p s t) :
    Stable p s t :=
  ⟨fun r h => writer.1.registers r (volatile_le h), writer.1.tags, writer.1.effects,
    writer.1.cycles, writer.1.choices, writer.2⟩

omit placement in
theorem Stable.put {p : Placement} {s t : Machine} (stable : Stable p s t)
    (r : Register) (value : RegisterType r) (permitted : mutable r = true) :
    Stable p s (put t r value) := by
  refine stable.trans ⟨?_, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩
  intro q unchanged
  apply read_put_other
  intro equal
  subst q
  simp [permitted] at unchanged

omit placement in
theorem Stable.patch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (physical : Address) (value : BitVec 8) (ordinary : p.ordinary physical) :
    Stable p s (VarintPut.RISCV64.patchByte t physical value) :=
  stable.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.insert ordinary value⟩

omit placement in
theorem Stable.patchWord {p : Placement} {s t : Machine} (stable : Stable p s t)
    (physical value : Address) (ordinary : ∀ i < 8, p.ordinary (physical + BitVec.ofNat 64 i)) :
    Stable p s (VarintPut.RISCV64.patchWord t physical value) := by
  have loop (indices : List Nat) (bounds : ∀ i ∈ indices, i < 8) {u : Machine}
      (frame : Stable p s u) :
      Stable p s (indices.foldl
        (fun m i => VarintPut.RISCV64.patchByte m (physical + BitVec.ofNat 64 i)
          ((value >>> (8 * i)).setWidth 8)) u) := by
    induction indices generalizing u with
    | nil => exact frame
    | cons i tail ih =>
      simp only [List.foldl_cons]
      apply ih (fun j member => bounds j (List.mem_cons_of_mem _ member))
      exact frame.patch _ _ (ordinary i (bounds i List.mem_cons_self))
  exact loop (List.range 8) (by simp) stable

structure Boundary (p : Placement) (initial : Machine) (base : Address)
    (inputs : List Region) (stack output : Region) : Prop where
  profile : ∀ t, Stable p initial t → DecodeProfile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    (Span ⟨base, executableExtent⟩ a n ∨
      Span ⟨writer base, VarintPut.RISCV64.executableExtent⟩ a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a,
    (Span stack a 8 ∨ ∃ r ∈ inputs, Span r a 8) →
    a.toNat % 8 = 0 → ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a,
    (Span stack a 8 ∨ ∃ r ∈ inputs, Span r a 8) →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → ∀ a, output.Contains a →
    VarintPut.RISCV64.OrdinaryByteWrite t a (p.physical a)
  writeWord : ∀ t, Stable p initial t → ∀ a, (Span stack a 8 ∨ Span output a 8) →
    a.toNat % 8 = 0 → VarintPut.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, (Span stack a 8 ∨ Span output a 8) → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, stack.Contains a ∨ output.Contains a → p.ordinary (p.physical a)
  outputCode : ∀ a, output.Contains a → ∀ i, i < VarintPut.RISCV64.imageBytes.length →
    p.physical a ≠ p.physical (writer base + BitVec.ofNat 64 i)
  noOutputAlias : ∀ a b, output.Contains a → output.Contains b →
    p.physical a = p.physical b → a = b

theorem Boundary.forWriter {p : Placement} {s t : Machine} {base : Address} {inputs : List Region}
    {stack output : Region} (b : Boundary p s base inputs stack output) (stable : Stable p s t) :
    VarintPut.RISCV64.Boundary p t (writer base) inputs output := by
  constructor
  · intro u kept
    let profile := b.profile u (stable.trans (Stable.fromWriter kept))
    exact ⟨profile.compressed, profile.noLandingPads⟩
  · intro u kept a n width inside
    exact b.fetch u (stable.trans (Stable.fromWriter kept)) a n width (.inr inside)
  · intro u kept a inside aligned
    exact b.read u (stable.trans (Stable.fromWriter kept)) a (.inr inside) aligned
  · intro u kept a inside
    exact b.readUnmasked u (stable.trans (Stable.fromWriter kept)) a (.inr inside)
  · intro u kept
    exact b.dataProfile u (stable.trans (Stable.fromWriter kept))
  · intro u kept
    exact b.write u (stable.trans (Stable.fromWriter kept))
  · intro u kept a loan aligned
    exact b.writeWord u (stable.trans (Stable.fromWriter kept)) a (.inr loan) aligned
  · intro a loan
    exact b.contiguous a (.inr loan)
  · intro a loan
    exact b.ordinary a (.inr loan)
  · exact b.outputCode
  · exact b.noOutputAlias

theorem Boundary.fetchContext {p : Placement} {s t : Machine} {base : Address}
    {inputs : List Region} {stack output : Region}
    (b : Boundary p s base inputs stack output) (stable : Stable p s t)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (image : ImageMapped (p.view t) base) (aligned : base.toNat % 2 = 0)
    (index : Fin 13) (pc : t.regs.get? .PC = some (sitePC base index)) :
    FetchContext (p.view t) t base index := by
  have listed : siteAt index ∈ sites := List.getElem_mem index.isLt
  have bounds := site_bounds listed
  have word : Span ⟨base, executableExtent⟩ (sitePC base index) 4 :=
    code_span base valid _ 4 bounds.1
  have low : Span ⟨base, executableExtent⟩ (sitePC base index) 2 :=
    code_span base valid _ 2 (by omega)
  have high : Span ⟨base, executableExtent⟩ (sitePC base index + 2#64) 2 := by
    change Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 (siteAt index).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span base valid _ 2 (by omega)
  exact ⟨image, aligned, b.profile t stable, pc, (b.fetch t stable _ 4 (.inr rfl) (.inl word)).ordinary,
    (b.fetch t stable _ 2 (.inl rfl) (.inl low)).ordinary,
    (b.fetch t stable _ 2 (.inl rfl) (.inl high)).ordinary⟩

theorem Boundary.writerEntry {p : Placement} {s t : Machine} {base input result target sp : Address}
    {inputs : List Region} {stack output : Region}
    (b : Boundary p s base inputs stack output) (stable : Stable p s t)
    (valid : (⟨writer base, VarintPut.RISCV64.executableExtent⟩ : Region).Valid)
    (image : VarintPut.RISCV64.ImageMapped (p.view t) (writer base))
    (codeAligned : (writer base).toNat % 2 = 0)
    (atPC : t.regs.get? .PC = some (writer base))
    (atIn : t.regs.get? .x10 = some input) (atOut : t.regs.get? .x11 = some result)
    (atLink : t.regs.get? .x1 = some target) (atSP : t.regs.get? .x2 = some sp)
    (inAligned : input.toNat % 8 = 0) (outAligned : result.toNat % 8 = 0)
    (spAligned : sp.toNat % 16 = 0) (inExtent : input.toNat + 8 ≤ 2^64)
    (outExtent : result.toNat + 8 ≤ 2^64) (targetAligned : Sail.BitVec.access target 0 = 0#1)
    (inputLoan : ∃ r ∈ inputs, Span r input 8) (outputLoan : Span output result 24)
    (apart : ∀ i < 8, ∀ j < 24, p.physical (input + BitVec.ofNat 64 i) ≠
      p.physical (result + BitVec.ofNat 64 j))
    (targetOutside : ∀ site ∈ VarintPut.RISCV64.sites,
      writer base + BitVec.ofNat 64 site.offset ≠ target) :
    VarintPut.RISCV64.Entry p t (writer base) input result target inputs output := by
  have pc : t.regs.get? .PC = some (VarintPut.RISCV64.sitePC (writer base) 0) := by
    have zero : VarintPut.RISCV64.sitePC (writer base) 0 = writer base := by
      change writer base + 0#64 = writer base
      exact BitVec.add_zero _
    rw [zero]
    exact atPC
  exact ⟨b.forWriter stable, valid, image, codeAligned, pc, atIn, atOut, atLink, inAligned, outAligned,
    inExtent, outExtent, targetAligned, inputLoan, outputLoan, ⟨sp, atSP, spAligned⟩, apart, targetOutside⟩

theorem Stable.prepare {p : Placement} {s t : Machine} (stable : Stable p s t) (base : Address)
    (i : Fin 13) : Stable p s (prepare base i t) :=
  stable.put .nextPC _ rfl

theorem Boundary.stackStore {p : Placement} {s t : Machine} {base sp address : Address}
    {inputs : List Region} {stack output : Region} {i : Fin 13}
    (b : Boundary p s base inputs stack output) (stable : Stable p s t)
    (ready : FetchContext (p.view t) t base i) (src : regidx) (imm : BitVec 12) (word : BitVec 64)
    (instruction : (siteAt i).scalar = .STORE (imm, src, .Regidx 2, 8))
    (known : (rX_bits src).run (prepare base i t) = .ok word (prepare base i t))
    (atSP : t.regs.get? .x2 = some sp) (aligned : address.toNat % 8 = 0)
    (loan : Span stack address 8) (effective : sp + imm.signExtend 64 = address) :
    let result := put (VarintPut.RISCV64.patchWord (prepare base i t) (p.physical address) word)
      .PC (sequential base i)
    fetchedStep base i t result ∧ Stable p s result := by
  have ram := b.writeWord _ (stable.prepare base i) address (.inl loan) aligned
  have store := ready.store_to_RAM src imm word instruction known
    ⟨ram.trans, ram.permit, ram.data, ram.unmasked, ram.mstatus, ram.user, ram.translationMode⟩ aligned atSP effective
  refine ⟨store, ((stable.prepare base i).patchWord (p.physical address) word ?_).put .PC _ rfl⟩
  intro j hj
  rw [← b.contiguous address (.inl loan) j hj]
  exact b.ordinary _ (.inl (loan j hj))

theorem Boundary.stackLoad {p : Placement} {s t : Machine} {base sp address : Address}
    {inputs : List Region} {stack output : Region} {i : Fin 13}
    (b : Boundary p s base inputs stack output) (stable : Stable p s t)
    (ready : FetchContext (p.view t) t base i) (dst : regidx) (reg : Register)
    (value : BitVec 64 → RegisterType reg) (imm : BitVec 12)
    (instruction : (siteAt i).scalar = .LOAD (imm, .Regidx 2, dst, false, 8))
    (permitted : mutable reg = true) (notNext : .nextPC ≠ reg)
    (write : ∀ word, (wX_bits dst word).run (prepare base i t) =
      .ok () (put (prepare base i t) reg (value word)))
    (atSP : t.regs.get? .x2 = some sp) (aligned : address.toNat % 8 = 0)
    (loan : Span stack address 8) (effective : sp + imm.signExtend 64 = address) :
    let word := mappedBytes (p.view t) address 8
    let result := put (put (prepare base i t) reg (value word)) .PC (sequential base i)
    fetchedStep base i t result ∧ Stable p s result := by
  let m := prepare base i t
  have prior := stable.prepare base i
  obtain ⟨status, mode, atStatus, mp, user, translates⟩ := b.dataProfile m prior
  have pointer : m.regs.get? .x2 = some sp := by
    change (prepare base i t).regs.get? .x2 = some sp
    rw [prepare, read_put_other _ _ _ _ (by decide)]
    exact atSP
  have mapEq : p.view m = p.view t := rfl
  have read := stack_read_from_RAM status mode atStatus mp user translates
    (b.read m prior address (.inl loan) aligned).ordinary aligned pointer effective
    (b.readUnmasked m prior address (.inl loan))
  rw [mapEq] at read
  have next : ∀ word, (put (prepare base i t) reg (value word)).regs.get? .nextPC =
      some (sequential base i) := by
    intro word
    rw [read_put_other _ _ _ _ notNext]
    exact read_put _ _ _
  exact ⟨ready.load_stack dst imm _ instruction read (write _) (next _),
    ((prior.put reg _ permitted).put .PC _ rfl)⟩

omit placement in
theorem mapped_equal {v w : LinuxMapping} {a : Address} (n : Nat)
    (same : ∀ i < n, v.byteAt (a + BitVec.ofNat 64 i) = w.byteAt (a + BitVec.ofNat 64 i)) :
    mappedBytes v a n = mappedBytes w a n := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => simpa [mappedBytes] using same 0 (by decide)
      | succ n =>
        simp only [mappedBytes]
        rw [show v.byteAt a = w.byteAt a by simpa using same 0 (by omega)]
        rw [ih (n + 1) (by omega) (a := a + 1#64)]
        intro i hi
        have eq := same (i + 1) (by omega)
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using eq

omit placement in
theorem mapped_saved_word (p : Placement) (s : Machine) (address value : Address)
    (contiguous : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) =
      p.physical address + BitVec.ofNat 64 i) :
    mappedBytes (p.view (VarintPut.RISCV64.patchWord s (p.physical address) value)) address 8 = value := by
  let ram := p.view (VarintPut.RISCV64.patchWord s (p.physical address) value)
  have lane (i : Nat) (hi : i < 8) :
      ram.byteAt (address + BitVec.ofNat 64 i) = value.extractLsb' (8 * i) 8 := by
    exact VarintPut.RISCV64.patchWord_view_index p s (p.physical address) value
      (address + BitVec.ofNat 64 i) i hi (contiguous i hi)
  have b0 : ram.byteAt address = value.extractLsb' 0 8 := by simpa using lane 0 (by decide)
  change mappedBytes ram address 8 = _
  simp only [mappedBytes, BitVec.add_assoc]
  rw [b0]
  rw [show 1#64 + 1#64 = 2#64 by decide,
    show 1#64 + 2#64 = 3#64 by decide, show 1#64 + 3#64 = 4#64 by decide,
    show 1#64 + 4#64 = 5#64 by decide, show 1#64 + 5#64 = 6#64 by decide,
    show 1#64 + 6#64 = 7#64 by decide]
  rw [lane 1 (by decide), lane 2 (by decide), lane 3 (by decide), lane 4 (by decide),
    lane 5 (by decide), lane 6 (by decide), lane 7 (by decide)]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

omit placement in
theorem mapped_outside_word (p : Placement) (s : Machine) (physical value address : Address)
    (apart : ∀ i < 8, ∀ j < 8, p.physical (address + BitVec.ofNat 64 i) ≠
      physical + BitVec.ofNat 64 j) :
    mappedBytes (p.view (VarintPut.RISCV64.patchWord s physical value)) address 8 =
      mappedBytes (p.view s) address 8 := by
  apply mapped_equal
  intro i hi
  exact VarintPut.RISCV64.patchWord_view_outside p s physical value _ (fun j hj => (apart i hi j hj).symm)

open VarintPut.RISCV64 in
omit placement in
theorem restrict_writer_output {p : Placement} {s : Libp2p.VarintLength.RISCV64.Machine} {base input out target : Address}
    {inputs : List Region} {whole part : Region}
    (e : VarintPut.RISCV64.Entry p s base input out target inputs whole)
    (subset : ∀ a, part.Contains a → whole.Contains a) (loan : Span part out 24) :
    VarintPut.RISCV64.Entry p s base input out target inputs part := by
  have span (a : Address) : Span part a 8 → Span whole a 8 :=
    fun h i hi => subset _ (h i hi)
  let b := e.boundary
  let subBoundary : VarintPut.RISCV64.Boundary p s base inputs part :=
    { profile := b.profile
      fetch := b.fetch
      read := b.read
      readUnmasked := b.readUnmasked
      dataProfile := b.dataProfile
      write := fun t h a ha => b.write t h a (subset a ha)
      writeWord := fun t h a ha aligned => b.writeWord t h a (span a ha) aligned
      contiguousWord := fun a ha => b.contiguousWord a (span a ha)
      ordinaryOutput := fun a ha => b.ordinaryOutput a (subset a ha)
      separateCode := fun a ha => b.separateCode a (subset a ha)
      distinctOutput := fun a c ha hc => b.distinctOutput a c (subset a ha) (subset c hc) }
  exact { e with boundary := subBoundary, outputLoan := loan }

open VarintPut.RISCV64 in
omit placement in
theorem widen_writer_frame {p : Placement} {s t : Libp2p.VarintLength.RISCV64.Machine} {whole part : Region}
    (frame : Frame p part s t) (subset : ∀ a, part.Contains a → whole.Contains a) :
    Frame p whole s t :=
  ⟨frame.stable, fun a h => frame.outside a (fun ⟨b, inside, eq⟩ => h ⟨b, subset b inside, eq⟩)⟩

end Libp2p.MplexHeader.RISCV64
