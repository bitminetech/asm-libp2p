import Proofs.FanoutListRISCV64BoardRAM
import Models.FanoutMaintainRISCV64Entry
import Proofs.FanoutMaintainRISCV64Fetch
import Proofs.IdxFindRISCV64RAM
import Proofs.WakeAtRISCV64RAM
noncomputable section
namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem Stable.refl (e : Boundary c p s) : Stable p s s :=
  ⟨fun _ _ => rfl,fun _ _ _ h => h,fun a => (e.mapped a).mp⟩

theorem Stable.trans (st : Stable p s t) (tu : Stable p t u) : Stable p s u :=
  ⟨fun r h => (tu.registers r h).trans (st.registers r h),
    fun r h k z => tu.initialized r h k (st.initialized r h k z),tu.mapped⟩

theorem Stable.put (h : Stable p s t) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (put t reg value) := by
  refine ⟨?_,?_,h.mapped⟩
  · intro r keep
    refine (read_put_other _ _ _ _ ?_).trans (h.registers r keep)
    intro eq
    subst r
    simp [allowed] at keep
  · intro r pc next known
    by_cases eq : r = reg
    · subst r
      rw [read_put]
      rfl
    rw [read_put_other _ _ _ _ eq]
    exact h.initialized r pc next known

theorem Stable.patch (h : Stable p s t) (a v : Address) : Stable p s (patchWord t a v) := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing t with
  | nil => exact h
  | cons i rest ih =>
    apply ih
    refine ⟨h.registers,h.initialized,?_⟩
    intro y hy
    have hh : (t.mem[y.toNat]?).isSome = true := h.mapped y hy
    change ((t.mem.insert (a + BitVec.ofNat 64 i).toNat
      ((v >>> (8 * i)).setWidth 8))[y.toNat]?).isSome = true
    rw [Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact hh

def advanceRegister (base : Address) (i : Fin 104) (s : Machine) (reg : Register)
    (value : RegisterType reg) : Machine :=
  put (put (prepared base i s) reg value) .PC (sequentialTarget base i)

theorem advance_stable {p : Mapping} {s t : Machine} (h : Stable p s t)
    (base : Address) (i : Fin 104) (reg : Register) (value : RegisterType reg)
    (allowed : volatile reg = true) : Stable p s (advanceRegister base i t reg value) :=
  ((h.put .nextPC _ rfl).put reg value allowed).put .PC _ rfl

def storeAdvanced (p : Mapping) (base : Address) (i : Fin 104) (s : Machine)
    (address word : Address) : Machine :=
  put (patchWord (prepared base i s) (p.physical address) word) .PC (sequentialTarget base i)

def returns (base caller : Address) (s : Machine) : Machine :=
  put (put (prepared base 103 s) .nextPC caller) .PC caller

theorem aligned_offset (address : Address) (offset : Nat)
    (aligned : address.toNat % 8 = 0) (multiple : offset % 8 = 0) :
    (address + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat, Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, multiple, Nat.zero_add]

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
  obtain ⟨compressed, landing, mul, v, sub⟩ := boundary.profile t stable
  have notReturned : t.regs.get? .PC ≠ some c.caller := by
    rw [pc]
    exact fun hit => boundary.returnOutside site listed (Option.some.inj hit)
  exact .next site notReturned listed pc (fetch_for_boundary boundary stable image listed pc)
    (decoded_with_extensions t compressed landing mul sub listed)
    (retire_site listed _ target pc effect next) rest

end Libp2p.FanoutMaintain.RISCV64
