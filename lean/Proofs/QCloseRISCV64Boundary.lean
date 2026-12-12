import Proofs.QCloseRISCV64Fetch
import Requirements.QCloseRISCV64
import Proofs.HandleRISCV64Boundary

noncomputable section

namespace Libp2p.QClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)
open MplexHeader.RISCV64 (physicalApart privateStack stackRegion mapped_equal Outside)
open ShellPollSet.RISCV64 (patchWord_outside)

theorem Stable.refl (p : Mapping) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩

theorem Stable.trans {p : Mapping} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u :=
  ⟨fun r allowed => (tu.registers r allowed).trans (st.registers r allowed),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices, st.ordinary.trans tu.ordinary⟩

theorem Stable.put {p : Mapping} {s t : Machine} (h : Stable p s t)
    (reg : Register) (value : RegisterType reg) (allowed : volatile reg = true) :
    Stable p s (put t reg value) := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices, h.ordinary⟩
  intro other keep
  refine (read_put_other _ _ _ _ ?_).trans (h.registers other keep)
  intro eq
  subst other
  simp [allowed] at keep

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

def advanceRegister (base : Address) (i : Fin 21) (s : Machine) (reg : Register)
    (val : RegisterType reg) : Machine := put (put (prepare base i s) reg val) .PC (sequential base i)

theorem advance_stable {p : Mapping} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 21) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

def storeAdvanced (p : Mapping) (base : Address) (i : Fin 21) (s : Machine)
    (address word : Address) : Machine :=
  put (patchWord (prepare base i s) (p.physical address) word) .PC (sequential base i)

def enterLeaf (base : Address) (s : Machine) : Machine :=
  put (put (put (prepare base 11 s) .nextPC (callee base)) .x1
    (sequential base 11)) .PC (callee base)

def returns (base caller : Address) (s : Machine) : Machine :=
  put (put (prepare base 20 s) .nextPC caller) .PC caller

structure Loaded (c : Call) (p : Mapping) (s : Machine) : Prop where
  wrapper : ImageMapped (p.view s) c.base
  leaf : QEvent.RISCV64.ImageMapped (p.view s) (callee c.base)

theorem Loaded.memory {c : Call} {p : Mapping} {s t : Machine} (h : Loaded c p s)
    (same : t.mem = s.mem) : Loaded c p t := by
  have maps : p.view t = p.view s := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, same]
  constructor <;> rw [maps]
  · exact h.wrapper
  · exact h.leaf

theorem aligned_offset (address : Address) (offset : Nat)
    (aligned : address.toNat % 8 = 0) (multiple : offset % 8 = 0) :
    (address + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat, Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, multiple, Nat.zero_add]

theorem Entry.ready {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 21)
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
  exact ⟨loaded.wrapper, e.textEven, physical, pc,
    (e.fetch t stable _ 4 (.inr rfl) (.inl word)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl lower)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl upper)).ordinary⟩


theorem frame_aligned {c : Call} (aligned : c.stack.toNat % 16 = 0) (extent : 48 ≤ c.stack.toNat) :
    c.frameBase.toNat % 8 = 0 := by
  change (c.stack - 48#64).toNat % 8 = 0
  rw [BitVec.toNat_sub_of_le extent]
  change (c.stack.toNat - 48) % 8 = 0
  omega

theorem slotSpan {c : Call} (valid : c.frame.Valid) (i : Nat) {n : Nat} (fits : i + n ≤ 48) :
    Span c.frame (c.slot i) n := by
  intro j inside
  unfold Call.slot
  rw [address_offset]
  exact region_contains_offset _ valid _ (by omega : i + j < 48)

theorem recordSpan {c : Call} (layout : QRoom.EventListCapacity c.request.header)
    (valid : c.state.Valid) {a : Address} (word : c.recordWord a) : Span c.state a 8 := by
  obtain ⟨fits, count | ⟨i, ptr⟩⟩ := word
  · subst a
    intro j inside
    unfold Call.queue
    rw [address_offset]
    have h := layout.2.1
    change 24 + _ ≤ _ at h
    exact region_contains_offset _ valid _ (by change _ < c.request.header.size.toNat; omega)
  · subst a
    intro j inside
    unfold Call.queue
    rw [address_offset]
    have h : (reservation c.request).offset + 32 ≤ c.request.header.size.toNat := fits
    have := i.isLt
    exact region_contains_offset _ valid _ (by change _ < c.request.header.size.toNat; omega)

theorem Entry.writableSpan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {a : Address} (word : c.writable a) : Span c.frame a 8 ∨ Span c.state a 8 := by
  rcases word with ⟨i, rfl⟩ | rec
  · exact .inl (slotSpan e.frameValid (8 * i.val) (by have := i.isLt; omega))
  · exact .inr (recordSpan e.layout e.stateValid rec)

theorem Entry.patchLoaded {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (loaded : Loaded c p t) {a : Address} (target : c.writable a) (value : Address) :
    Loaded c p (patchWord t (p.physical a) value) := by
  have unchanged (text : Region) (avoid : ∀ j < 8, ∀ x, text.Contains x →
      p.physical (a + BitVec.ofNat 64 j) ≠ p.physical x) (x : Address)
      (isText : text.Contains x) :
      (p.view (patchWord t (p.physical a) value)).byteAt x = (p.view t).byteAt x := by
    change ((patchWord t (p.physical a) value).mem[(p.physical x).toNat]?).getD 0 =
      (t.mem[(p.physical x).toNat]?).getD 0
    rw [patchWord_outside]
    intro j hj eq
    exact avoid j hj x isText ((e.contiguous a target j hj).trans eq.symm)
  have sep := e.writableSpan target
  constructor
  · intro i hi
    rw [unchanged c.text (fun j hj x atText => sep.elim
      (fun frame => e.frameText _ (frame j hj) x atText)
      (fun state => e.stateText _ (state j hj) x atText)) (c.base + BitVec.ofNat 64 i)
      (region_contains_offset _ e.textValid i (by rw [image_length] at hi; change i < 52; omega))]
    exact loaded.wrapper i hi
  · intro i hi
    rw [unchanged c.leafText (fun j hj x atText => sep.elim
      (fun frame => e.frameLeaf _ (frame j hj) x atText)
      (fun state => e.stateLeaf _ (state j hj) x atText)) (callee c.base + BitVec.ofNat 64 i)
      (region_contains_offset _ e.leafValid i (by
        have h : QEvent.RISCV64.image.length ≤ QEvent.RISCV64.executableExtent := by decide +kernel
        change i < QEvent.RISCV64.executableExtent
        omega))]
    exact loaded.leaf i hi

theorem Entry.unchanged {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    {a b : Address} (writable : c.writable a) (value : Address)
    (avoid : ∀ i < 8, ∀ j < 8, p.physical (b + BitVec.ofNat 64 i) ≠ p.physical (a + BitVec.ofNat 64 j)) :
    mappedBytes (p.view (patchWord t (p.physical a) value)) b 8 = mappedBytes (p.view t) b 8 := by
  apply mapped_equal
  intro i hi
  change ((patchWord t (p.physical a) value).mem[(p.physical (b + BitVec.ofNat 64 i)).toNat]?).getD 0 =
    (t.mem[(p.physical (b + BitVec.ofNat 64 i)).toNat]?).getD 0
  rw [patchWord_outside]
  intro j hj
  rw [← e.contiguous a writable j hj]
  exact avoid i hi j hj

end Libp2p.QClose.RISCV64
