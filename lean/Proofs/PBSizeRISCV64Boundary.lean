import Models.PBSizeRISCV64Call
import Proofs.PBSizeRISCV64Fetch
import Proofs.VarintLengthRISCV64Output
import Proofs.ShellPollEventsRISCV64Boundary
import Proofs.PBSizeRISCV64Steps

namespace Libp2p.PBSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset patchWord patchByte)

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨fun r unchanged => (tu.registers r unchanged).trans (st.registers r unchanged),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices⟩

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

theorem Stable.site_grants {p : Placement} {s t : Machine} {base : Address}
    {field length output stop : Address} (boundary : Boundary p s base field length output stop)
    (stable : Stable p s t) (index : Fin 22) :
    OrdinaryRead (p.view t) t (sitePC base index) 4 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC base index) 2 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC base index + 2#64) 2 (.InstructionFetch ()) := by
  have member : siteAt index ∈ sites := List.getElem_mem index.isLt
  have bounds := site_bounds member
  have word : Span ⟨base, executableExtent⟩ (sitePC base index) 4 :=
    code_span base boundary.codeValid _ 4 bounds.1
  have lower : Span ⟨base, executableExtent⟩ (sitePC base index) 2 :=
    code_span base boundary.codeValid _ 2 (by omega)
  have upper : Span ⟨base, executableExtent⟩ (sitePC base index + 2#64) 2 := by
    change Span ⟨base, executableExtent⟩
      (base + BitVec.ofNat 64 (siteAt index).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span base boundary.codeValid _ 2 (by omega)
  exact ⟨(boundary.fetch t stable _ 4 (Or.inr rfl) word).ordinary,
    (boundary.fetch t stable _ 2 (Or.inl rfl) lower).ordinary,
    (boundary.fetch t stable _ 2 (Or.inl rfl) upper).ordinary⟩


theorem stable_write {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 22) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true) :
    Stable p s (writeAdvanced base i t r v) :=
  ((stable.put .nextPC _ rfl).put r v allowed).put .PC _ rfl

theorem stable_branch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 22) (target : Address) :
    Stable p s (put (put (prepared base i t) .nextPC target) .PC target) :=
  ((stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl

theorem stable_fallthrough {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 22) :
    Stable p s (put (prepared base i t) .PC (sequentialTarget base i)) :=
  (stable.put .nextPC _ rfl).put .PC _ rfl

theorem MemStable.image {p : Placement} {s t : Machine} {base : Address}
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base) :
    ImageMapped (p.view t) base := by
  simpa only [ImageMapped, Placement.view, same] using imageHere

theorem MemStable.view {p : Placement} {s t : Machine} (same : t.mem = s.mem) :
    p.view t = p.view s := by
  simp only [Placement.view, same]

theorem stable_patch {p : Placement} {s t : Machine} {base field length output stop : Address}
    (b : Boundary p s base field length output stop) (stable : Stable p s t) (value : Address) :
    Stable p s (patchWord t (p.physical output) value) := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact stable
  | cons i rest ih =>
    apply ih
    · exact ⟨⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩, stable.2.trans (RAMFrame.insert (b.ordinaryOutput i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem image_patched {p : Placement} {s t : Machine} {base field length output stop : Address}
    (b : Boundary p s base field length output stop) (loaded : ImageMapped (p.view t) base)
    (value : Address) : ImageMapped (p.view (patchWord t (p.physical output) value)) base := by
  intro i bound
  unfold Placement.view
  change ((patchWord t (p.physical output) value).mem[(p.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  rw [Libp2p.ShellPollEvents.RISCV64.patchWord_outside _ _ _ _ (b.separateCode i (by omega))]
  exact loaded i bound

theorem Run.trans {base : Address} {a b c : Machine} {x y : List (Fin 22)}
    (ab : Run base x a b) (bc : Run base y b c) : Run base (x ++ y) a c := by
  induction ab with
  | refl => exact bc
  | next step _ ih => exact .next step (ih bc)

theorem at_prepared {s : Machine} {base : Address} {i : Fin 22}
    (pc : s.regs.get? .PC = some (sitePC base i)) :
    (prepared base i s).regs.get? .PC = some (sitePC base i) := by
  rw [prepared, read_put_other _ _ _ _ (by decide)]
  exact pc

theorem advance_pc (base : Address) (i j : Fin 22)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem retire {p : Placement} {initial s updated : Machine} {base field length output stop : Address}
    (b : Boundary p initial base field length output stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (i : Fin 22) (target : Address)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) updated)
    (npc : updated.regs.get? .nextPC = some target) :
    StepAt base i s (put updated .PC target) := by
  obtain ⟨whole, lower, upper⟩ := Stable.site_grants b stable i
  have member := siteAt_mem i
  have profile := b.profile s stable
  exact .step pc (fetch_site loaded b.even profile.1 member pc whole lower upper)
    (decoded_with_extensions s profile.1 profile.2 member) (retire_site member _ _ pc effect npc)

theorem retire_write {p : Placement} {initial s : Machine} {base field length output stop : Address}
    (b : Boundary p initial base field length output stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (i : Fin 22)
    (pc : s.regs.get? .PC = some (sitePC base i)) (r : Register) (value : RegisterType r)
    (notPC : r ≠ .nextPC)
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (put (prepared base i s) r value)) :
    StepAt base i s (writeAdvanced base i s r value) := by
  exact retire b stable loaded i _ pc effect
    ((read_put_other _ _ _ _ (fun h => notPC h.symm)).trans (read_put _ _ _))

theorem retire_jump {p : Placement} {initial s : Machine} {base field length output stop : Address}
    (b : Boundary p initial base field length output stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (i : Fin 22)
    (pc : s.regs.get? .PC = some (sitePC base i)) (target : Address)
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (put (prepared base i s) .nextPC target)) :
    StepAt base i s (jumpAdvanced base i s target) :=
  retire b stable loaded i target pc effect (read_put _ _ _)

theorem retire_fallthrough {p : Placement} {initial s : Machine} {base field length output stop : Address}
    (b : Boundary p initial base field length output stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base) (i : Fin 22)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (prepared base i s)) :
    StepAt base i s (fallthrough base i s) :=
  retire b stable loaded i _ pc effect (read_put _ _ _)

end Libp2p.PBSize.RISCV64
