import Requirements.StreamAppendRISCV64
import Proofs.StreamAppendRISCV64Fetch
import Proofs.QEventRISCV64Support

namespace Libp2p.StreamAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (address_offset)

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩

theorem Kept.trans {s t u : Machine} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨fun r keep => (tu.registers r keep).trans (st.registers r keep),
   tu.tags.trans st.tags,tu.effects.trans st.effects,tu.cycles.trans st.cycles,tu.choices.trans st.choices⟩

theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s := ⟨Kept.refl s, RAMFrame.refl _ _⟩

theorem Stable.put {p : Placement} {s t : Machine} (h : Stable p s t)
    (r : Register) (value : RegisterType r) (canChange : volatile r = true) :
    Stable p s (put t r value) := by
  refine ⟨h.1.trans ⟨?_,rfl,rfl,rfl,rfl⟩,h.2⟩
  intro other keep
  exact read_put_other t r other value (fun eq => by subst other; simp [canChange] at keep)

theorem Stable.prepare {c : Call} {p : Placement} {s t : Machine} (h : Stable p s t) (n : Fin 18) :
    Stable p s (prepared c n t) :=
  h.put .nextPC _ rfl

theorem Stable.siteGrants {p : Placement} {s t : Machine} {c : Call}
    (e : Entry c p s) (h : Stable p s t) (n : Fin 18) :
    OrdinaryRead (p.view t) t (sitePC c n) 4 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC c n) 2 (.InstructionFetch ()) ∧
    OrdinaryRead (p.view t) t (sitePC c n + 2#64) 2 (.InstructionFetch ()) := by
  have fits := (site_bounds (siteAt_mem n)).1
  have upper : Span ⟨c.base, executableExtent⟩ (sitePC c n + 2#64) 2 := by
    change Span ⟨c.base, executableExtent⟩
      (c.base + BitVec.ofNat 64 (siteAt n).offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base e.codeValid _ 2 (by omega)
  exact ⟨(e.fetch t h _ 4 (.inr rfl) (code_span c.base e.codeValid _ 4 fits)).ordinary,
    (e.fetch t h _ 2 (.inl rfl) (code_span c.base e.codeValid _ 2 (by omega))).ordinary,
    (e.fetch t h _ 2 (.inl rfl) upper).ordinary⟩

theorem atSite {p : Placement} {s t u : Machine} {c : Call} (e : Entry c p s) (h : Stable p s t)
    (n : Fin 18) (pc : t.regs.get? .PC = some (sitePC c n))
    (image : ImageMapped (p.view t) c.base) (same : observe c n t = expectedEvent c n)
    (effect : (executeScalar (siteAt n).scalar).run (prepared c n t) = .ok (.Retire_Success ()) u)
    (dst : Address) (next : u.regs.get? .nextPC = some dst) :
    Step c (expectedEvent c n) t (put u .PC dst) := by
  have member := siteAt_mem n
  have profile := e.profile t h
  obtain ⟨four,low,high⟩ := h.siteGrants e n
  refine ⟨n,?_,pc,fetch_site image e.even profile.1 member pc four low high,
    decoded_with_extensions t profile.1 profile.2 member,
    retire_site member _ dst pc effect next,same.symm⟩
  intro ended
  exact e.returnOutside (siteAt n) member (Option.some.inj (pc.symm.trans ended))

end Libp2p.StreamAppend.RISCV64
