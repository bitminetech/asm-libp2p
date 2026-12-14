import Proofs.MsIsRISCV64Fetch
import Requirements.MsIsRISCV64
import Proofs.HandleRISCV64Boundary

noncomputable section

namespace Libp2p.MsIs.RISCV64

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
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices, st.ordinary.trans tu.ordinary⟩

theorem Stable.put {p : Placement} {s t : Machine} (h : Stable p s t)
    (reg : Register) (value : RegisterType reg) (allowed : volatile reg = true) :
    Stable p s (put t reg value) := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices, h.ordinary⟩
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
    · exact ⟨h.registers, h.tags, h.effects, h.cycles, h.choices,
        h.ordinary.trans (RAMFrame.insert (ordinary i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

def advanceRegister (base : Address) (i : Fin 24) (s : Machine) (reg : Register)
    (val : RegisterType reg) : Machine := put (put (prepare base i s) reg val) .PC (sequential base i)

theorem advance_stable {p : Placement} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 24) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

def storeAdvanced (p : Placement) (base : Address) (i : Fin 24) (s : Machine)
    (address word : Address) : Machine :=
  put (patchWord (prepare base i s) (p.physical address) word) .PC (sequential base i)

structure Loaded (c : Call) (p : Placement) (s : Machine) : Prop where
  wrapper : ImageMapped (p.view s) c.base
  compare : ByteComparison.RISCV64.ImageMapped (p.view s) (callee c.base)
  equal : ByteEquality.RISCV64.ImageMapped (p.view s) (ByteComparison.RISCV64.callee (callee c.base))

theorem Loaded.memory {c : Call} {p : Placement} {s t : Machine} (h : Loaded c p s)
    (same : t.mem = s.mem) : Loaded c p t := by
  have maps : p.view t = p.view s := by simp only [Placement.view, same]
  exact ⟨maps.symm ▸ h.wrapper, maps.symm ▸ h.compare, maps.symm ▸ h.equal⟩

theorem Entry.ready {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 24)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    FetchContext (p.view t) t c.base i := by
  have valid := e.valid c.text (by simp [Call.protected, Call.code])
  have even := e.codeAligned c.text (by simp [Call.code])
  have lower : Span c.text (sitePC c.base i) 2 := code_span c.base valid _ 2 (by
    have := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
    omega)
  have word : Span c.text (sitePC c.base i) 4 := code_span c.base valid _ 4
    (site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)).1
  have upper : Span c.text (sitePC c.base i + 2#64) 2 := by
    change Span c.text (c.base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base valid _ 2 (by
      have := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
      omega)
  have area : c.text ∈ c.code := by simp [Call.code]
  exact ⟨loaded.wrapper, even, e.profile t stable, pc,
    (e.fetch t stable _ 4 (.inr rfl) ⟨_, area, word⟩).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) ⟨_, area, lower⟩).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) ⟨_, area, upper⟩).ordinary⟩

theorem frame_valid {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    c.frame.Valid := e.valid _ (by simp [Call.protected])

theorem output_valid {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    c.outputRegion.Valid := e.valid _ (by simp [Call.protected])

theorem Entry.writableSpan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {a : Address} (allowed : c.writable a) :
    Span c.frame a 8 ∨ Span c.outputRegion a 8 := by
  rcases allowed with ⟨i, rfl⟩ | rfl
  · left
    intro j hj
    rw [Call.slot, address_offset]
    exact region_contains_offset c.frame (frame_valid e) _ (by
      change 8 * i.val + j < 80
      have := i.isLt
      omega)
  · right
    intro j hj
    exact region_contains_offset c.outputRegion (output_valid e) j hj

theorem Entry.patchLoaded {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (loaded : Loaded c p t) {a : Address} (target : c.writable a) (value : Address) :
    Loaded c p (patchWord t (p.physical a) value) := by
  have keep (text : Region) (listed : text ∈ c.code) (x : Address) (valid : text.Contains x) :
      (p.view (patchWord t (p.physical a) value)).byteAt x = (p.view t).byteAt x := by
    change ((patchWord t (p.physical a) value).mem[(p.physical x).toNat]?).getD 0 =
      (t.mem[(p.physical x).toNat]?).getD 0
    rw [patchWord_outside]
    intro j hj same
    have eq := (e.contiguous a target j hj).trans same.symm
    rcases e.writableSpan target with span | span
    · exact e.framePrivate text (List.mem_append_left _ (List.mem_append_left _ listed)) _
        (span j hj) x valid eq
    · exact e.outputPrivate text (List.mem_append_left _ (List.mem_append_left _ listed)) _
        (span j hj) x valid eq
  have inside (r : Region) (listed : r ∈ c.code) (j : Nat) (hj : j < r.size) :
      r.Contains (r.base + BitVec.ofNat 64 j) :=
    region_contains_offset _ (e.valid r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ listed)))) j hj
  constructor
  · intro i hi
    have size : i < c.text.size := by rw [image_length] at hi; change i < 70; omega
    exact (keep c.text (by simp [Call.code]) _ (inside c.text (by simp [Call.code]) i size)).trans (loaded.wrapper i hi)
  · intro i hi
    have limit : ByteComparison.RISCV64.image.length ≤ c.compareText.size := by
      change ByteComparison.RISCV64.image.length ≤ ByteComparison.RISCV64.executableExtent
      decide +kernel
    exact (keep c.compareText (by simp [Call.code]) _
      (inside c.compareText (by simp [Call.code]) i (Nat.lt_of_lt_of_le hi limit))).trans (loaded.compare i hi)
  · intro i hi
    have limit : ByteEquality.RISCV64.image.length ≤ c.equalText.size := by
      change ByteEquality.RISCV64.image.length ≤ ByteEquality.RISCV64.executableExtent
      decide +kernel
    exact (keep c.equalText (by simp [Call.code]) _
      (inside c.equalText (by simp [Call.code]) i (Nat.lt_of_lt_of_le hi limit))).trans (loaded.equal i hi)

end Libp2p.MsIs.RISCV64
