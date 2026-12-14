import Proofs.AppStreamRISCV64Fetch
import Proofs.StreamRISCV64Boundary
import Proofs.WakeAtRISCV64RAM
import Requirements.AppStreamRISCV64
import Proofs.HandleRISCV64Boundary
open Libp2p.ConnHandle.RISCV64 (read_x1 read_x2 read_x5 read_x10 write_x1 write_x5 write_x11)

noncomputable section

namespace Libp2p.AppStream.RISCV64

set_option linter.unusedSectionVars false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)
open MplexHeader.RISCV64 (physicalApart privateStack stackRegion mapped_equal Outside)
open ShellPollSet.RISCV64 (patchWord_outside)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]

omit placement in
theorem Stable.refl (p : Mapping) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩

omit placement in
theorem Stable.trans {p : Mapping} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u :=
  ⟨fun r allowed => (tu.registers r allowed).trans (st.registers r allowed),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices, st.ordinary.trans tu.ordinary⟩

omit placement in
theorem Stable.put {p : Mapping} {s t : Machine} (h : Stable p s t)
    (reg : Register) (value : RegisterType reg) (allowed : volatile reg = true) :
    Stable p s (put t reg value) := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices, h.ordinary⟩
  intro other keep
  refine (read_put_other _ _ _ _ ?_).trans (h.registers other keep)
  intro eq
  subst other
  simp [allowed] at keep

omit placement in
theorem Stable.patch {p : Mapping} {s t : Machine} (h : Stable p s t) (a v : Address)
    (ordinary : ∀ i < 8, p.ordinary (a + BitVec.ofNat 64 i)) :
    Stable p s (patchWord t a v) := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact h
  | cons i rest ih =>
    apply ih
    · exact ⟨h.registers, h.tags, h.effects, h.cycles, h.choices,
        h.ordinary.trans (RAMFrame.insert (ordinary i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

def advanceRegister (base : Address) (i : Fin 23) (s : Machine) (reg : Register)
    (value : RegisterType reg) : Machine :=
  put (put (prepare base i s) reg value) .PC (sequential base i)

theorem advance_stable {p : Mapping} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 23) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

def storeAdvanced (p : Mapping) (base : Address) (i : Fin 23) (s : Machine)
    (address word : Address) : Machine :=
  put (patchWord (prepare base i s) (p.physical address) word) .PC (sequential base i)

def enterLeaf (base : Address) (s : Machine) : Machine :=
  put (put (put (prepare base 5 s) .nextPC (leaf base)) .x1
    (sequential base 5)) .PC (leaf base)

def returns (base caller : Address) (s : Machine) : Machine :=
  put (put (prepare base 22 s) .nextPC caller) .PC caller

theorem Loaded.memory {c : Call} {p : Mapping} {s t : Machine} (h : Loaded c p s)
    (same : t.mem = s.mem) : Loaded c p t := by
  have maps : p.view t = p.view s := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, same]
  constructor <;> rw [maps]
  · exact h.wrapper
  · exact h.stream
  · exact h.slot

omit placement in
theorem aligned_offset (address : Address) (offset : Nat)
    (aligned : address.toNat % 8 = 0) (multiple : offset % 8 = 0) :
    (address + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat, Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, multiple, Nat.zero_add]

omit placement in
theorem frame_aligned {c : Call} (aligned : c.stack.toNat % 16 = 0) :
    c.frameBase.toNat % 8 = 0 := by
  have input : c.stack.toNat % 8 = 0 := by omega
  change (c.stack - 32#64).toNat % 8 = 0
  rw [BitVec.sub_eq_add_neg]
  have constant : -32#64 = BitVec.ofNat 64 (2^64 - 32) := by decide +kernel
  rw [constant]
  exact aligned_offset c.stack (2^64 - 32) input (by decide)

theorem Boundary.frameSpan {c : Call} {p : Mapping} {s : Machine} (e : Boundary c p s)
    {a : Address} (word : c.frameWord a) : Span c.wholeFrame a 8 := by
  rcases word with ⟨i, rfl⟩
  intro j hj
  unfold Call.frameAt
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (by change i.val * 8 + j < 64; have := i.isLt; omega)

theorem Boundary.ready {c : Call} {p : Mapping} {s t : Machine} (e : Boundary c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 23)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    FetchContext (p.view t) t c.base i := by
  have bounds := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  have word : Span c.text (sitePC c.base i) 4 := code_span c.base e.textValid _ 4 bounds.1
  have lower : Span c.text (sitePC c.base i) 2 := code_span c.base e.textValid _ 2 (by omega)
  have upper : Span c.text (sitePC c.base i + 2#64) 2 := by
    change Span c.text (c.base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base e.textValid _ 2 (by omega)
  have physical := e.profile t stable
  exact ⟨loaded.wrapper, e.textEven, ⟨physical.1, physical.2.1⟩, pc,
    (e.fetch t stable _ 4 (.inr rfl) (.inl word)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl lower)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl upper)).ordinary⟩

theorem Boundary.patchLoaded {c : Call} {p : Mapping} {s t : Machine} (e : Boundary c p s)
    (loaded : Loaded c p t) {a : Address} (frame : c.frameWord a) (value : Address) :
    Loaded c p (patchWord t (p.physical a) value) := by
  have unchanged (text : Region) (apart : physicalApart p c.wholeFrame text)
      (address : Address) (isText : text.Contains address) :
      (p.view (patchWord t (p.physical a) value)).byteAt address = (p.view t).byteAt address := by
    change ((patchWord t (p.physical a) value).mem[(p.physical address).toNat]?).getD 0 =
      (t.mem[(p.physical address).toNat]?).getD 0
    rw [patchWord_outside]
    intro j hj eq
    have apart' := apart _ (e.frameSpan frame j hj) address isText
    apply apart'
    rw [e.contiguous a (.inl frame) j hj]
    exact eq.symm
  constructor
  · intro i hi
    rw [unchanged c.text e.frameText _ (region_contains_offset _ e.textValid i (by
      rw [image_length] at hi; change i < 64; omega))]
    exact loaded.wrapper i hi
  · intro i hi
    have length : Stream.RISCV64.image.length = 38 := Stream.RISCV64.image_length
    have member : c.streamText.Contains (leaf c.base + BitVec.ofNat 64 i) :=
      region_contains_offset _ e.streamTextValid i (by rw [length] at hi; change i < 40; omega)
    rw [unchanged c.streamText e.frameStream _ member]
    exact loaded.stream i hi
  · intro i hi
    have length : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
    have member : c.slotText.Contains (Stream.RISCV64.leaf (leaf c.base) + BitVec.ofNat 64 i) :=
      region_contains_offset _ e.slotTextValid i (by change i < Slot.RISCV64.executableExtent; omega)
    rw [unchanged c.slotText e.frameSlot _ member]
    exact loaded.slot i hi

theorem Boundary.store {c : Call} {p : Mapping} {s t : Machine} (e : Boundary c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 23) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src : regidx) (imm : BitVec 12) (word address : Address)
    (instruction : (siteAt i).scalar = .STORE (imm, src, r 2, 8))
    (known : (rX_bits src).run (prepare c.base i t) = .ok word (prepare c.base i t))
    (stack : t.regs.get? .x2 = some c.frameBase)
    (effective : c.frameBase + imm.signExtend 64 = address)
    (frame : c.frameWord address) (aligned : address.toNat % 8 = 0) :
    let next := storeAdvanced p c.base i t address word
    fetchedStep c.base i t next ∧ Stable p s next ∧ Loaded c p next := by
  have prep := stable.put .nextPC (sequential c.base i) rfl
  have ram := e.write (prepare c.base i t) prep address (.inl frame)
  refine ⟨(e.ready stable loaded i pc).store_to_RAM src imm word instruction known ram aligned stack effective,
    (prep.patch _ _ (e.ordinary address (.inl frame))).put .PC _ rfl, ?_⟩
  exact (e.patchLoaded (loaded.memory (s := t) (t := prepare c.base i t) rfl) frame word).memory rfl

theorem Boundary.load {c : Call} {p : Mapping} {s t : Machine} (e : Boundary c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 23) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg) (imm : BitVec 12) (pointer address : Address)
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (known : (rX_bits src).run (prepare c.base i t) = .ok pointer (prepare c.base i t))
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (aligned : address.toNat % 8 = 0)
    (write : ∀ value, (wX_bits dst value).run (prepare c.base i t) = .ok () (put (prepare c.base i t) reg (castWord value)))
    (notNext : .nextPC ≠ reg) (volatileReg : volatile reg = true) :
    let word := mappedBytes (p.view t) address 8
    let next := advanceRegister c.base i t reg (castWord word)
    fetchedStep c.base i t next ∧ Stable p s next ∧ Loaded c p next := by
  have prep := stable.put .nextPC (sequential c.base i) rfl
  obtain ⟨status, mode, atStatus, mp, user, modeRun⟩ := e.dataProfile _ prep
  have ram := (e.read _ prep address allowed).ordinary
  have unmasked := e.readUnmasked _ prep address allowed
  have read := WakeAt.RISCV64.input_vmem_from_RAM status mode atStatus mp user modeRun
    ram aligned src known effective unmasked
  change (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run
    (prepare c.base i t) = .ok (.Ok (mappedBytes (p.view t) address 8)) (prepare c.base i t) at read
  refine ⟨(e.ready stable loaded i pc).load_word src dst imm _ instruction read (write _) ?_,
    advance_stable stable _ i reg _ volatileReg, loaded.memory rfl⟩
  rw [read_put_other _ _ _ _ notNext]
  exact read_put _ _ _

end Libp2p.AppStream.RISCV64
