import Models.PeerEvictRISCV64Contract
import Proofs.PeerEvictRISCV64Fetch
import Proofs.IdxFindRISCV64RAM
import Proofs.WakeAtRISCV64RAM
noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)
theorem Stable.refl (p : Mapping) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.refl _ _⟩

theorem Stable.trans {p : Mapping} {s t u : Machine} (st : Stable p s t) (tu : Stable p t u) :
    Stable p s u :=
  ⟨fun r allowed => (tu.registers r allowed).trans (st.registers r allowed),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices, st.ordinary.trans tu.ordinary⟩

theorem Stable.put {p : Mapping} {s t : Machine} (h : Stable p s t)
    (reg : Register) (value : RegisterType reg) (allowed : volatile reg = true) :
    Stable p s (put t reg value) := by
  refine ⟨?_, h.tags, h.effects, h.cycles, h.choices, h.ordinary⟩
  intro other keep
  refine (read_put_other _ _ _ _ ?_).trans (h.registers other keep)
  intro eq
  subst other
  simp [allowed] at keep

theorem Stable.patch {p : Mapping} {s t : Machine} (h : Stable p s t) (a v : Address)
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

def advanceRegister (base : Address) (i : Fin 32) (s : Machine) (reg : Register)
    (value : RegisterType reg) : Machine :=
  put (put (prepared base i s) reg value) .PC (sequentialTarget base i)

theorem advance_stable {p : Mapping} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 32) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

def storeAdvanced (p : Mapping) (base : Address) (i : Fin 32) (s : Machine)
    (address word : Address) : Machine :=
  put (patchWord (prepared base i s) (p.physical address) word) .PC (sequentialTarget base i)

def enterLeaf (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 27 s) .nextPC (leaf base)) .x1
    (sequentialTarget base 27)) .PC (leaf base)

def returns (base caller : Address) (s : Machine) : Machine :=
  put (put (prepared base 31 s) .nextPC caller) .PC caller

theorem aligned_offset (address : Address) (offset : Nat)
    (aligned : address.toNat % 8 = 0) (multiple : offset % 8 = 0) :
    (address + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat, Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, multiple, Nat.zero_add]

theorem frame_aligned {c : Call} (aligned : c.stack.toNat % 16 = 0) :
    c.frameBase.toNat % 8 = 0 := by
  have input : c.stack.toNat % 8 = 0 := by omega
  change (c.stack - 16#64).toNat % 8 = 0
  rw [BitVec.sub_eq_add_neg]
  have constant : -16#64 = BitVec.ofNat 64 (2^64 - 16) := by decide +kernel
  rw [constant]
  exact aligned_offset c.stack (2^64 - 16) input (by decide)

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
    (boundary.fetch t stable _ 4 (Or.inr rfl) (.inl whole)).ordinary
    (boundary.fetch t stable _ 2 (Or.inl rfl) (.inl low)).ordinary
    (boundary.fetch t stable _ 2 (Or.inl rfl) (.inl high)).ordinary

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
  obtain ⟨mul,_,zmul⟩ := boundary.multiplyProfile t stable
  have notReturned : t.regs.get? .PC ≠ some c.caller := by
    rw [pc]
    exact fun hit => boundary.returnOutside site listed (Option.some.inj hit)
  exact .next site notReturned listed pc (fetch_for_boundary boundary stable image listed pc)
    (decoded_with_extensions t compressed landing mul zmul listed)
    (retire_site listed _ target pc effect next) rest

end Libp2p.PeerEvict.RISCV64
