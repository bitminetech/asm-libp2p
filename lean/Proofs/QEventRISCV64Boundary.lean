import Proofs.ShellPollSetRISCV64Boundary
import Requirements.QEventRISCV64
import Proofs.QEventRISCV64Fetch
import Proofs.VarintLengthRISCV64Output

namespace Libp2p.QEvent.RISCV64
set_option maxRecDepth 5000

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

theorem Stable.trans {p : Placement} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u := ⟨st.1.trans tu.1, st.2.trans tu.2⟩

theorem Stable.put {p : Placement} {s t : Machine} (stable : Stable p s t)
    (r : Register) (value : RegisterType r) (permitted : volatile r = true) :
    Stable p s (put t r value) := by
  refine ⟨stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, stable.2⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [permitted] at unchanged

theorem Stable.site_grants {p : Placement} {s t : Machine} {c : Call} (boundary : Boundary c p s)
    (stable : Stable p s t) (index : Fin 20) :
    OrdinaryRead (p.view t) t (sitePC c.base index) 4 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC c.base index) 2 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC c.base index + 2#64) 2 (.InstructionFetch ()) := by
  have member : siteAt index ∈ sites := List.getElem_mem index.isLt
  have bounds := site_bounds member
  have word : Span ⟨c.base, executableExtent⟩ (sitePC c.base index) 4 :=
    code_span c.base boundary.codeValid _ 4 bounds.1
  have lower : Span ⟨c.base, executableExtent⟩ (sitePC c.base index) 2 :=
    code_span c.base boundary.codeValid _ 2 (by omega)
  have upper : Span ⟨c.base, executableExtent⟩ (sitePC c.base index + 2#64) 2 := by
    change Span ⟨c.base, executableExtent⟩
      (c.base + BitVec.ofNat 64 (siteAt index).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base boundary.codeValid _ 2 (by omega)
  exact ⟨(boundary.fetch t stable _ 4 (Or.inr rfl) word).ordinary,
    (boundary.fetch t stable _ 2 (Or.inl rfl) lower).ordinary,
    (boundary.fetch t stable _ 2 (Or.inl rfl) upper).ordinary⟩


theorem stable_write {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 20) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true) :
    Stable p s (writeAdvanced base i t r v) :=
  ((stable.put .nextPC _ rfl).put r v allowed).put .PC _ rfl

theorem stable_branch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 20) (target : Address) :
    Stable p s (put (put (prepared base i t) .nextPC target) .PC target) :=
  ((stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl

theorem stable_fallthrough {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 20) :
    Stable p s (put (prepared base i t) .PC (sequentialTarget base i)) :=
  (stable.put .nextPC _ rfl).put .PC _ rfl

theorem MemStable.image {p : Placement} {s t : Machine} {base : Address}
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base) :
    ImageMapped (p.view t) base := by
  simpa only [ImageMapped, Placement.view, same] using imageHere

theorem MemStable.view {p : Placement} {s t : Machine} (same : t.mem = s.mem) :
    p.view t = p.view s := by
  simp only [Placement.view, same]

def storedOutput (base physical value : Address) (i : Fin 20) (t : Machine) : Machine :=
  put (patchWord (prepared base i t) physical value) .PC (sequentialTarget base i)

theorem stable_patch_word {p : Placement} {s t : Machine} {c : Call}
    (b : Boundary c p s) (stable : Stable p s t) (address value : Address)
    (fits : c.request.enough) (access : Writable c address) :
    Stable p s (patchWord t (p.physical address) value) := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact stable
  | cons i rest ih =>
    apply ih
    · exact ⟨⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩, stable.2.trans (RAMFrame.insert (b.ordinary address fits access i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

theorem writer_byte {c : Call} {a : Address} (layout : c.request.Layout)
    (fits : c.request.enough) (grant : Writable c a) (j : Nat) (hj : j < 8) :
    (∃ k < c.request.header.size.toNat, a + BitVec.ofNat 64 j = c.atState k) ∨
    a = c.output := by
  have span := c.request.bounds layout fits
  have fit := layout.1.2.1
  unfold QRoom.headerBytes at fit
  cases grant with
  | count => exact .inl ⟨16 + j, by omega, address_offset _ _ _⟩
  | last => exact .inl ⟨c.request.last + j, by omega, address_offset _ _ _⟩
  | size => exact .inl ⟨c.request.offset + j, by omega, address_offset _ _ _⟩
  | kind => exact .inl ⟨c.request.offset + 8 + j, by omega, address_offset _ _ _⟩
  | output => exact .inr rfl

theorem image_patched_word {p : Placement} {s t : Machine} {c : Call}
    (b : Boundary c p s) (loaded : ImageMapped (p.view t) c.base)
    (address value : Address) (fits : c.request.enough) (access : Writable c address) :
    ImageMapped (p.view (patchWord t (p.physical address) value)) c.base := by
  intro i bound
  unfold Placement.view
  change ((patchWord t (p.physical address) value).mem[(p.physical (c.base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  have unaffected (j : Nat) (hj : j < 8) :
      p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical address + BitVec.ofNat 64 j := by
    rcases writer_byte b.layout fits access j hj with ⟨k, hk, state⟩ | rfl
    · rw [← b.contiguous address fits access j hj, state]
      exact b.separateStateCode i (by omega) k hk
    · exact b.separateOutputCode i (by omega) j hj
  rw [patchWord_outside _ _ _ _ unaffected]
  exact loaded i bound

end Libp2p.QEvent.RISCV64
