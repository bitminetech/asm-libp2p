import Proofs.OutDropRISCV64Fetch
import Requirements.OutDropRISCV64Equal
import Proofs.QCloseRISCV64Boundary

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)
open MplexHeader.RISCV64 (physicalApart)

theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩

theorem Stable.trans {p : Placement} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u :=
  ⟨fun r allowed => (tu.regs r allowed).trans (st.regs r allowed),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices, st.ordinary.trans tu.ordinary⟩

theorem Stable.put {p : Placement} {s t : Machine} (h : Stable p s t)
    (reg : Register) (value : RegisterType reg) (allowed : volatile reg = true) :
    Stable p s (put t reg value) := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices, h.ordinary⟩
  intro other keep
  refine (read_put_other _ _ _ _ ?_).trans (h.regs other keep)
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
    · exact ⟨h.regs, h.tags, h.effects, h.cycles, h.choices,
        h.ordinary.trans (RAMFrame.insert (ordinary i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem slotSpan {c : Call} (valid : c.frame.Valid) (i : Fin 10) :
    Span c.frame (c.slot i.val) 8 := by
  intro j hj
  unfold Call.slot
  rw [address_offset]
  apply region_contains_offset c.frame valid
  change 8 * i.val + j < 80
  have hi := i.isLt
  omega

theorem spanHeader {c : Call} (valid : c.buffer.Valid) : Span c.buffer c.state 8 := by
  intro j hj
  apply region_contains_offset c.buffer valid
  change j < 8 + capacity
  omega

theorem frameAligned {c : Call} (aligned : c.stack.toNat % 16 = 0) (extent : 80 ≤ c.stack.toNat) :
    c.frameBase.toNat % 8 = 0 := by
  change (c.stack - 80#64).toNat % 8 = 0
  rw [BitVec.toNat_sub_of_le extent]
  change (c.stack.toNat - 80) % 8 = 0
  omega

theorem slotAligned {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) (i : Nat) :
    (c.slot i).toNat % 8 = 0 :=
  QClose.RISCV64.aligned_offset _ _ (frameAligned e.stackAligned e.stackFits) (by omega)

structure Loaded (c : Call) (p : Placement) (s : Machine) : Prop where
  wrapper : ImageMapped (p.view s) c.base
  leaf : Copy.RISCV64.ImageMapped (p.view s) (callee c.base)

theorem Loaded.memory {c : Call} {p : Placement} {s t : Machine} (h : Loaded c p s)
    (same : t.mem = s.mem) : Loaded c p t := by
  have maps : p.view t = p.view s := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, same]
  constructor <;> rw [maps]
  · exact h.wrapper
  · exact h.leaf

theorem Entry.ready {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 30)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    FetchContext (p.view t) t c.base i := by
  have bounds := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  have word : Span c.text (sitePC c.base i) 4 := code_span c.base e.textValid _ 4 bounds.1
  have lower : Span c.text (sitePC c.base i) 2 := code_span c.base e.textValid _ 2 (by omega)
  have upper : Span c.text (sitePC c.base i + 2#64) 2 := by
    change Span c.text (c.base + BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base e.textValid _ 2 (by omega)
  exact ⟨loaded.wrapper, e.textEven, e.profile t stable, pc,
    (e.fetch t stable _ 4 (.inr rfl) (.inl word)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl lower)).ordinary,
    (e.fetch t stable _ 2 (.inl rfl) (.inl upper)).ordinary⟩

end Libp2p.OutDrop.RISCV64
