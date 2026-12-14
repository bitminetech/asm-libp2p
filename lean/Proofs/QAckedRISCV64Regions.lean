import Proofs.QAckedRISCV64Saved

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


open VarintLength.RISCV64 (region_contains_offset)

theorem leafStack : leafCode c ≠ stackRegion c :=
  fun eq => (by decide : 74 ≠ 128) (congrArg Region.size eq)

theorem leafWrap : leafCode c ≠ wrapCode c :=
  fun eq => (by decide : 74 ≠ 112) (congrArg Region.size eq)

theorem resumeSpan (e : Entry c p s saved) : Span (wrapCode c) c.leaf.stop 2 :=
  bytes_span (e.valid _ (by simp [regions])) 46 2 (by change 46+2 ≤ 112;decide)

theorem leafOutside (e : Entry c p s saved) {site : QStreamOf.RISCV64.Site}
    (mem : site ∈ QStreamOf.RISCV64.sites) :
    c.leaf.base + BitVec.ofNat 64 site.offset ≠ c.leaf.stop ∧
    c.leaf.base + BitVec.ofNat 64 site.offset ≠ c.stop := by
  have small := (QStreamOf.RISCV64.site_bounds mem).1
  have bound : site.offset < (leafCode c).size := by change site.offset < 74;change site.offset+4 ≤ 74 at small;omega
  have neq : leafCode c ≠ stopRegion c := fun eq => (by decide : 74 ≠ 2) (congrArg Region.size eq)
  have x := e.virtSeparate _ (by simp [regions]) _ (by simp [regions]) leafWrap site.offset bound
    46 (by change 46 < 112;decide)
  have y := e.virtSeparate _ (by simp [regions]) _ (by simp [regions]) neq site.offset bound
    0 (by change 0 < 2;decide)
  exact ⟨x,by simpa [byteIn,stopRegion,leafCode] using y⟩

theorem slotValid (e : Entry c p s saved) (k : Fin 16) : (⟨c.slot k,8⟩ : Region).Valid := by
  have fit := e.valid (stackRegion c) (by simp [regions])
  change c.frame.toNat + 128 ≤ 2^64 at fit
  change (c.slot k).toNat + 8 ≤ 2^64
  have h := k.isLt
  rw [Call.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k.val*8 < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem resumeEven (e : Entry c p s saved) : Sail.BitVec.access c.leaf.stop 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  change (c.base + 46#64).toNat % 2 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  have h := e.codeEven
  change (c.base.toNat + 46) % 2 = 0
  omega

theorem fieldBounds (e : Entry c p s saved) {off n : Nat} (fit : off + n ≤ c.lookup.extent) :
    Span (stateRegion c) (c.field off) n :=
  bytes_span (e.valid _ (by simp [regions])) off n fit

theorem fieldRead (e : Entry c p s saved) {off n : Nat} (fit : off + n ≤ c.lookup.extent)
    (mem : t.mem = (withInput c p s saved).mem) :
    mappedBytes (p.view t) (c.field off) n = mappedBytes (p.view s) (c.field off) n :=
  (sameData mem p _ n).trans (inputOther e (by simp [regions]) (stackState e).symm (fieldBounds e fit))

theorem lookupReads (e : Entry c p s saved) {a : Address} {n : Nat}
    (grant : QStreamOf.RISCV64.Readable c.leaf a n) :
    (n = 4 ∨ n = 8) ∧ Readable c a n := by
  have hi : 2008 ≤ c.lookup.geometry.start := c.lookup.layout.streams.startAfterHeader
  have ext : c.lookup.geometry.start + c.lookup.geometry.count * 368 ≤ c.lookup.extent :=
    c.lookup.layout.streams.inState
  cases grant with
  | input => exact ⟨.inr rfl,.inl (slot_span e 14)⟩
  | count => exact ⟨.inr rfl,.inr (.inl (fieldBounds e (off:=1320) (by omega)))⟩
  | start => exact ⟨.inr rfl,.inr (.inl (fieldBounds e (off:=1312) (by omega)))⟩
  | map => exact ⟨.inr rfl,.inr (.inl (fieldBounds e (off:=1488) (by omega)))⟩
  | index h => exact ⟨.inl rfl,.inr (.inl (fieldBounds e (c.lookup.map_fits h).1))⟩
  | live h =>
    have fit := (c.lookup.record_fits h).2.1
    exact ⟨.inl rfl,.inr (.inl (fieldBounds e (off:=c.lookup.slot+4) (by omega)))⟩
  | id h _ => exact ⟨.inr rfl,.inr (.inl (fieldBounds e (c.lookup.record_fits h).2.1))⟩

omit placement in
theorem stableLookup (h : Stable p s t) (k : QStreamOf.RISCV64.Stable p t u) : Stable p s u := by
  refine h.trans ⟨⟨?_,k.1.tags,k.1.effects,k.1.cycles,k.1.choices⟩,k.2⟩
  intro r hr
  apply k.1.registers
  cases r <;> first | rfl | contradiction

end Libp2p.QAcked.RISCV64
