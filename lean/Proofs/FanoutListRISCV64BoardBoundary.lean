import Proofs.CandidatesRISCV64Boundary
import Proofs.FanoutListRISCV64BoardRAM
import Models.CandidatesRISCV64Contract
import Proofs.CandidatesRISCV64Fetch
import Proofs.IdxFindRISCV64RAM
import Proofs.WakeAtRISCV64RAM
noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)
theorem Stable.refl (p : Mapping) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _,fun _ h => h,fun _ h => h⟩

theorem Stable.trans {p : Mapping} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u :=
  ⟨fun r allowed => (tu.registers r allowed).trans (st.registers r allowed),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices, st.ordinary.trans tu.ordinary,
    fun r h => tu.registersPresent r (st.registersPresent r h),
    fun n h => tu.bytesPresent n (st.bytesPresent n h)⟩

theorem Stable.put {p : Mapping} {s t : Machine} (h : Stable p s t)
    (reg : Register) (value : RegisterType reg) (allowed : volatile reg = true) :
    Stable p s (put t reg value) := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices, h.ordinary,?_,h.bytesPresent⟩
  · intro other keep
    refine (read_put_other _ _ _ _ ?_).trans (h.registers other keep)
    intro eq
    subst other
    simp [allowed] at keep
  · intro r known
    by_cases eq : r = reg
    · subst r
      rw [read_put]
      rfl
    rw [read_put_other _ _ _ _ eq]
    exact h.registersPresent r known

theorem Stable.insert {p : Mapping} {s t : Machine} (h : Stable p s t)
    (a : Word) (v : BitVec 8) (ok : p.ordinary a) :
    Stable p s (VarintLength.RISCV64.patchByte t a v) := by
  refine ⟨h.registers,h.tags,h.effects,h.cycles,h.choices,
    h.ordinary.trans (RAMFrame.insert ok v),h.registersPresent,?_⟩
  intro n hn
  change ((t.mem.insert a.toNat v)[n]?).isSome = true
  have hmem : (t.mem[n]?).isSome = true := h.bytesPresent n hn
  by_cases eq : a.toNat = n <;> simp [Std.ExtHashMap.getElem?_insert,eq,hmem]

theorem advance_stable {p : Mapping} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 80) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

theorem fetch_for_boundary {placement : Placement} {s t : Machine}
    {c : Call} {site : Site}
    (boundary : Boundary c placement s)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) c.base)
    (listed : site ∈ sites) (pc : t.regs.get? .PC = some (c.base + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run t = .ok (Encoding.fetchResult site.encoding) t := by
  obtain ⟨bound, _, _⟩ := site_bounds listed
  have whole := code_span c.base boundary.textValid site.offset 4 bound
  have low := code_span c.base boundary.textValid site.offset 2 (by omega)
  have high : Span ⟨c.base, executableExtent⟩
      (c.base + BitVec.ofNat 64 site.offset + 2#64) 2 := by
    change Span _ (c.base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2) 2
    rw [address_offset]
    exact code_span c.base boundary.textValid (site.offset + 2) 2 (by omega)
  have compressed := (boundary.profile t stable).1
  exact fetch_site image boundary.even compressed listed pc
    (boundary.fetch t stable _ 4 (Or.inr rfl) whole).ordinary
    (boundary.fetch t stable _ 2 (Or.inl rfl) low).ordinary
    (boundary.fetch t stable _ 2 (Or.inl rfl) high).ordinary

theorem step_for_boundary {placement : Placement} {s t updated : Machine}
    {c : Call} {target : Address} {site : Site}
    (boundary : Boundary c placement s)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) c.base)
    (listed : site ∈ sites) (pc : t.regs.get? .PC = some (c.base + BitVec.ofNat 64 site.offset))
    (effect : (executeScalar site.scalar).run
      (put t .nextPC (c.base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) updated)
    (next : updated.regs.get? .nextPC = some target)
    {trace final} (rest : Segment c.base c.caller (put updated .PC target) trace final) :
    Segment c.base c.caller t (observe c.base site t :: trace) final := by
  obtain ⟨compressed, landing⟩ := boundary.profile t stable
  have notReturned : t.regs.get? .PC ≠ some c.caller := by
    rw [pc]
    exact fun hit => boundary.returnOutside site listed (Option.some.inj hit)
  exact .next site notReturned listed pc (fetch_for_boundary boundary stable image listed pc)
    (decoded_with_extensions t compressed landing listed)
    (retire_site listed _ target pc effect next) rest

end Libp2p.Candidates.RISCV64.OnBoard
