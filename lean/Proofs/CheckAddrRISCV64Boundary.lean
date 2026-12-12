import Requirements.CheckAddrRISCV64
import Proofs.CheckAddrRISCV64Fetch
import Proofs.VarintLengthRISCV64Output

namespace Libp2p.CheckAddr.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset )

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
    (stable : Stable p s t) (index : Fin 9) :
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
    (base : Address) (i : Fin 9) (r : Register) (v : RegisterType r)
    (allowed : volatile r = true) :
    Stable p s (writeAdvanced base i t r v) :=
  ((stable.put .nextPC _ rfl).put r v allowed).put .PC _ rfl

theorem stable_branch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 9) (target : Address) :
    Stable p s (put (put (prepared base i t) .nextPC target) .PC target) :=
  ((stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl

theorem stable_fallthrough {p : Placement} {s t : Machine} (stable : Stable p s t)
    (base : Address) (i : Fin 9) :
    Stable p s (put (prepared base i t) .PC (sequentialTarget base i)) :=
  (stable.put .nextPC _ rfl).put .PC _ rfl

theorem MemStable.image {p : Placement} {s t : Machine} {base : Address}
    (same : t.mem = s.mem) (imageHere : ImageMapped (p.view s) base) :
    ImageMapped (p.view t) base := by
  simpa only [ImageMapped, Placement.view, same] using imageHere

theorem MemStable.view {p : Placement} {s t : Machine} (same : t.mem = s.mem) :
    p.view t = p.view s := by
  simp only [Placement.view, same]

def jumpAdvanced (base : Address) (i : Fin 9) (t : Machine) (target : Address) : Machine :=
  put (put (prepared base i t) .nextPC target) .PC target

end Libp2p.CheckAddr.RISCV64
