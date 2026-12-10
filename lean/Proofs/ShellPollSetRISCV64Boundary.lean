import Models.ShellPollSetRISCV64Call
import Proofs.ShellPollSetRISCV64Fetch
import Proofs.VarintLengthRISCV64Output

namespace Libp2p.ShellPollSet.RISCV64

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
    {socket events indexWord array stop : Address} (boundary : Boundary p s base socket events indexWord array stop)
    (stable : Stable p s t) (index : Fin 10) :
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
    (base : Address) (i : Fin 10) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true) :
    Stable p s (writeAdvanced base i t r v) :=
  ((stable.put .nextPC _ rfl).put r v allowed).put .PC _ rfl

theorem stable_branch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 10) (target : Address) :
    Stable p s (put (put (prepared base i t) .nextPC target) .PC target) :=
  ((stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl

theorem stable_fallthrough {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 10) :
    Stable p s (put (prepared base i t) .PC (sequentialTarget base i)) :=
  (stable.put .nextPC _ rfl).put .PC _ rfl

theorem MemStable.image {p : Placement} {s t : Machine} {base : Address}
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base) :
    ImageMapped (p.view t) base := by
  simpa only [ImageMapped, Placement.view, same] using imageHere

theorem MemStable.view {p : Placement} {s t : Machine} (same : t.mem = s.mem) :
    p.view t = p.view s := by
  simp only [Placement.view, same]

def jumpAdvanced (base : Address) (i : Fin 10) (t : Machine) (target : Address) : Machine :=
  put (put (prepared base i t) .nextPC target) .PC target

def fallthrough (base : Address) (i : Fin 10) (t : Machine) : Machine :=
  put (prepared base i t) .PC (sequentialTarget base i)

def stored (base physical value : Address) (t : Machine) : Machine :=
  put (patchWord (prepared base 7 t) physical value) .PC (sequentialTarget base 7)

theorem stable_patch {p : Placement} {s t : Machine} {base socket events index array stop : Address}
    (b : Boundary p s base socket events index array stop) (stable : Stable p s t) (value : Address) :
    Stable p s (patchWord t (p.physical (record p s index array)) value) := by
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

theorem patchWord_outside (s : Machine) (physical value other : Address)
    (apart : ∀ i < 8, other ≠ physical + BitVec.ofNat 64 i) :
    (patchWord s physical value).mem[other.toNat]? = s.mem[other.toNat]? := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j member => valid j (by simp [member]))]
    have neq : (physical + BitVec.ofNat 64 i).toNat ≠ other.toNat :=
      fun same => apart i (valid i (by simp)) (BitVec.eq_of_toNat_eq same).symm
    simp only [patchByte, Std.ExtHashMap.getElem?_insert, beq_iff_eq, neq, if_false]

theorem image_patched {p : Placement} {s t : Machine} {base socket events index array stop : Address}
    (b : Boundary p s base socket events index array stop) (loaded : ImageMapped (p.view t) base)
    (value : Address) : ImageMapped (p.view (patchWord t (p.physical (record p s index array)) value)) base := by
  intro i bound
  unfold Placement.view
  change ((patchWord t (p.physical (record p s index array)) value).mem[(p.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have fit : image.length ≤ executableExtent := by decide +kernel
  rw [patchWord_outside _ _ _ _ (b.separateCode i (by omega))]
  exact loaded i bound

end Libp2p.ShellPollSet.RISCV64
