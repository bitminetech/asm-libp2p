import Proofs.ShellPollSetRISCV64Boundary
import Requirements.QStreamBindRISCV64
import Proofs.QStreamBindRISCV64Fetch
import Proofs.VarintLengthRISCV64Output

namespace Libp2p.QStreamBind.RISCV64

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

theorem Stable.site_grants {p : Placement} {s t : Machine} {c : Call} (boundary : Boundary c p s)
    (stable : Stable p s t) (index : Fin 21) :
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
    (base : Address) (i : Fin 21) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true) :
    Stable p s (writeAdvanced base i t r v) :=
  ((stable.put .nextPC _ rfl).put r v allowed).put .PC _ rfl

theorem stable_branch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 21) (target : Address) :
    Stable p s (put (put (prepared base i t) .nextPC target) .PC target) :=
  ((stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl

theorem stable_fallthrough {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 21) :
    Stable p s (put (prepared base i t) .PC (sequentialTarget base i)) :=
  (stable.put .nextPC _ rfl).put .PC _ rfl

theorem MemStable.image {p : Placement} {s t : Machine} {base : Address}
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base) :
    ImageMapped (p.view t) base := by
  simpa only [ImageMapped, Placement.view, same] using imageHere

theorem MemStable.view {p : Placement} {s t : Machine} (same : t.mem = s.mem) :
    p.view t = p.view s := by
  simp only [Placement.view, same]

def storedHandle (base physical value : Address) (i : Fin 21) (t : Machine) : Machine :=
  put (patchWord (prepared base i t) physical value) .PC (sequentialTarget base i)

def storedMap (base physical : Address) (value : BitVec 32) (i : Fin 21) (t : Machine) : Machine :=
  put (patchU32 (prepared base i t) physical value) .PC (sequentialTarget base i)

theorem stable_patch_handle {p : Placement} {s t : Machine} {c : Call}
    (b : Boundary c p s) (stable : Stable p s t) (value : Address) :
    Stable p s (patchWord t (p.physical c.handleAddress) value) := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact stable
  | cons i rest ih =>
    apply ih
    · exact ⟨⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩, stable.2.trans (RAMFrame.insert (b.ordinaryHandle i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

theorem image_patched_handle {p : Placement} {s t : Machine} {c : Call}
    (b : Boundary c p s) (loaded : ImageMapped (p.view t) c.base)
    (value : Address) : ImageMapped (p.view (patchWord t (p.physical c.handleAddress) value)) c.base := by
  intro i bound
  unfold Placement.view
  change ((patchWord t (p.physical c.handleAddress) value).mem[(p.physical (c.base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  rw [patchWord_outside _ _ _ _ (b.separateHandleCode i (by omega))]
  exact loaded i bound

set_option maxRecDepth 4096 in
theorem patchU32_outside (s : Machine) (q valueAddress : Address) (value : BitVec 32)
    (apart : ∀ i < 4, q ≠ valueAddress + BitVec.ofNat 64 i) :
    (patchU32 s valueAddress value).mem[q.toNat]? = s.mem[q.toNat]? := by
  unfold patchU32
  generalize hx : List.range 4 = indices
  have valid : ∀ i ∈ indices, i < 4 := by rw [← hx]; simp
  clear hx
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons, ih _ (fun j member => valid j (by simp [member]))]
    simp only [patchByte, Std.ExtHashMap.getElem?_insert]
    rw [if_neg]
    intro eq
    have eqBits : q = valueAddress + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      exact (beq_iff_eq.mp eq).symm
    exact apart i (valid i (by simp)) eqBits

theorem stable_patch_map {p : Placement} {s t : Machine} {c : Call}
    (b : Boundary c p s) (stable : Stable p s t) (inRange : c.binding.key < c.binding.geometry.count) (value : BitVec 32) :
    Stable p s (patchU32 t (p.physical c.mapAddress) value) := by
  unfold patchU32
  generalize hx : List.range 4 = indices
  have valid : ∀ i ∈ indices, i < 4 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact stable
  | cons i rest ih =>
    apply ih
    · exact ⟨⟨stable.1.registers, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩, stable.2.trans (RAMFrame.insert (b.ordinaryMap inRange i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])


theorem image_patched_map {p : Placement} {s t : Machine} {c : Call}
    (b : Boundary c p s) (loaded : ImageMapped (p.view t) c.base)
    (value : BitVec 32) : ImageMapped (p.view (patchU32 t (p.physical c.mapAddress) value)) c.base := by
  intro i bound
  unfold Placement.view
  change ((patchU32 t (p.physical c.mapAddress) value).mem[(p.physical (c.base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  rw [patchU32_outside _ _ _ _ (b.separateMapCode i (by omega))]
  exact loaded i bound

end Libp2p.QStreamBind.RISCV64
