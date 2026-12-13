import Proofs.SendsPartialRISCV64Fetch
import Requirements.SendsPartialRISCV64
import Proofs.HandleRISCV64Boundary

noncomputable section

namespace Libp2p.SendsPartial.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)
open MplexHeader.RISCV64 (physicalApart privateStack stackRegion mapped_equal Outside)
open ShellPollSet.RISCV64 (patchWord_outside)

theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩

theorem Stable.trans {p : Placement} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u :=
  ⟨fun r allowed => (tu.registers r allowed).trans (st.registers r allowed),
    tu.tags.trans st.tags, tu.output.trans st.output, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices, st.memory.trans tu.memory⟩

theorem Stable.put {p : Placement} {s t : Machine} (h : Stable p s t)
    (reg : Register) (value : RegisterType reg) (allowed : volatile reg = true) :
    Stable p s (put t reg value) := by
  refine ⟨?_, h.tags, h.output, h.cycles, h.choices, h.memory⟩
  intro other keep
  refine (read_put_other _ _ _ _ ?_).trans (h.registers other keep)
  intro eq
  subst other
  simp [allowed] at keep

theorem Stable.patch {p : Placement} {s t : Machine} (h : Stable p s t) (a v : Address)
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
    · exact ⟨h.registers, h.tags, h.output, h.cycles, h.choices,
        h.memory.trans (RAMFrame.insert (ordinary i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

def advanceRegister (base : Address) (i : Fin 27) (s : Machine) (reg : Register)
    (val : RegisterType reg) : Machine := put (put (prepare base i s) reg val) .PC (sequential base i)

theorem advance_stable {p : Placement} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 27) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

def storeAdvanced (p : Placement) (base : Address) (i : Fin 27) (s : Machine)
    (address word : Address) : Machine :=
  put (patchWord (prepare base i s) (p.physical address) word) .PC (sequential base i)

structure Loaded (c : Call) (p : Placement) (s : Machine) : Prop where
  wrapper : ImageMapped (p.view s) c.base
  flags : PartialFlags.RISCV64.ImageMapped (p.view s) (flagsEntry c.base)
  topic : TopicAt.RISCV64.ImageMapped (p.view s) (topicEntry c.base)

theorem Loaded.memory {c : Call} {p : Placement} {s t : Machine} (h : Loaded c p s)
    (same : t.mem = s.mem) : Loaded c p t := by
  have maps : p.view t = p.view s := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, same]
  constructor <;> rw [maps]
  · exact h.wrapper
  · exact h.flags
  · exact h.topic

theorem aligned_offset (address : Address) (offset : Nat)
    (aligned : address.toNat % 8 = 0) (multiple : offset % 8 = 0) :
    (address + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat, Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, multiple, Nat.zero_add]

theorem Entry.ready {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 27)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    FetchContext (p.view t) t c.base i := by
  have bounds := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  have valid : c.text.Valid := e.valid _ (by simp [Call.regions])
  have word : Span c.text (sitePC c.base i) 4 := code_span c.base valid _ 4 bounds.1
  have lower : Span c.text (sitePC c.base i) 2 := code_span c.base valid _ 2 (by omega)
  have upper : Span c.text (sitePC c.base i + 2#64) 2 := by
    change Span c.text (c.base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base valid _ 2 (by omega)
  have physical := e.profile t stable
  exact ⟨loaded.wrapper, e.textEven, ⟨physical.1, physical.2.1⟩, pc,
    (e.fetch t stable _ 4 (.inr rfl) (.inl word)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl lower)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl upper)).ordinary⟩


theorem frame_aligned {c : Call} (aligned : c.stack.toNat % 16 = 0) (extent : 48 ≤ c.stack.toNat) :
    c.frameBase.toNat % 8 = 0 := by
  change (c.stack - 48#64).toNat % 8 = 0
  rw [BitVec.toNat_sub_of_le extent]
  change (c.stack.toNat - 48) % 8 = 0
  omega

theorem slotSpan {c : Call} (valid : c.frame.Valid) (i : Fin 6) :
    Span c.frame (c.slot i.val) 8 := by
  intro j inside
  unfold Call.slot
  rw [address_offset]
  exact region_contains_offset _ valid _ (by have := i.isLt; change 8 * i.val + j < 48; omega)

theorem Entry.writableSpan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {a : Address} (word : c.writable a) : Span c.frame a 8 ∨ Span c.outputRegion a 8 := by
  rcases word with rfl | ⟨i, rfl⟩
  · exact .inr (fun j hj => region_contains_offset _
      (e.valid c.outputRegion (by simp [Call.regions])) j hj)
  · exact .inl (slotSpan (e.valid c.frame (by simp [Call.regions])) i)

theorem Entry.patchLoaded {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (loaded : Loaded c p t) {a : Address} (target : c.writable a) (value : Address) :
    Loaded c p (patchWord t (p.physical a) value) := by
  have different (text : Region)
      (fr : text ∈ [c.text, c.flagsText, c.topicText, c.returnText, c.stateRegion, c.queryRegion, c.outputRegion])
      (out : text ∈ [c.text, c.flagsText, c.topicText, c.returnText, c.stateRegion, c.queryRegion])
      (x : Address) (isText : text.Contains x) :
      (p.view (patchWord t (p.physical a) value)).byteAt x = (p.view t).byteAt x := by
    change ((patchWord t (p.physical a) value).mem[(p.physical x).toNat]?).getD 0 =
      (t.mem[(p.physical x).toNat]?).getD 0
    rw [patchWord_outside]
    intro j hj eq
    have bad := (e.contiguous a target j hj).trans eq.symm
    rcases e.writableSpan target with frame | output
    · exact e.framePhysical text fr _ (frame j hj) x isText bad
    · exact e.outputPhysical text out _ (output j hj) x isText bad
  constructor
  · intro i hi
    change (p.view (patchWord t (p.physical a) value)).byteAt (c.text.base + BitVec.ofNat 64 i) = _
    rw [different c.text (by simp) (by simp) _
      (region_contains_offset _ (e.valid c.text (by simp [Call.regions])) i
        (by rw [image_length] at hi; change i < 72; omega))]
    exact loaded.wrapper i hi
  · intro i hi
    change (p.view (patchWord t (p.physical a) value)).byteAt (c.flagsText.base + BitVec.ofNat 64 i) = _
    rw [different c.flagsText (by simp) (by simp) _
      (region_contains_offset _ (e.valid c.flagsText (by simp [Call.regions])) i (by
        have h : PartialFlags.RISCV64.image.length ≤ PartialFlags.RISCV64.executableExtent := by decide +kernel
        change i < PartialFlags.RISCV64.executableExtent
        omega))]
    exact loaded.flags i hi
  · intro i hi
    change (p.view (patchWord t (p.physical a) value)).byteAt (c.topicText.base + BitVec.ofNat 64 i) = _
    rw [different c.topicText (by simp) (by simp) _
      (region_contains_offset _ (e.valid c.topicText (by simp [Call.regions])) i (by
        have h : TopicAt.RISCV64.image.length ≤ TopicAt.RISCV64.executableExtent := by decide +kernel
        change i < TopicAt.RISCV64.executableExtent
        omega))]
    exact loaded.topic i hi

theorem Entry.unchanged {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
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

end Libp2p.SendsPartial.RISCV64
