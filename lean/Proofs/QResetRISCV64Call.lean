import Proofs.QResetRISCV64Prefix
import Proofs.QEventRISCV64Equal

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000

theorem Entry.enter {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    (a : Active c p s t 11) :
    ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
      fetchedStep c.base 11 (applyPeerWrites t writes) (applyPeerWrites (enterLeaf c.base t) writes) := by
  intro writes safe
  let u := applyPeerWrites t writes
  have context := (b.peerReady a.stable a.loaded 11 a.pc writes safe).2.2
  have next : (prepare c.base 11 u).regs.get? .nextPC = some (sequential c.base 11) := read_put _ _ _
  have pc : (prepare c.base 11 u).regs.get? .PC = some (sitePC c.base 11) :=
    (prepare_read (by decide)).trans context.pc
  have grants := (b.peerReady a.stable a.loaded 11 a.pc writes safe).1.put .nextPC (sequential c.base 11) rfl
  have eff := MplexHeader.RISCV64.execute_call (prepare c.base 11 u) (sitePC c.base 11)
    (sequential c.base 11) _ pc next (by rw [call_target]; exact b.leafTarget)
    (b.profile _ grants).compressed
  rw [call_target] at eff
  have ran := context.retire eff (leaf c.base)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have commutes : enterLeaf c.base u = applyPeerWrites (enterLeaf c.base t) writes := by
    change enterLeaf c.base (applyPeerWrites t writes) = _
    simp only [enterLeaf, prepare_peers, VarintLength.RISCV64.put_peers]
  exact commutes ▸ ran

theorem stable_extend {p : Mapping} {s t u : Machine} (h : Stable p s t)
    (next : QEvent.RISCV64.Stable p t u) : Stable p s u := by
  refine h.trans ⟨?_, next.1.tags, next.1.effects, next.1.cycles, next.1.choices, next.2⟩
  intro r keep
  apply next.1.registers
  cases r <;> simp_all [volatile, QEvent.RISCV64.volatile]

theorem frame_slot {c : Call} (n : Nat) (i : Nat) :
    c.slot n + BitVec.ofNat 64 i = c.slot (n + i) := by
  unfold Call.slot
  rw [address_offset]

theorem Entry.resumeWithin {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    Span c.text (sequential c.base 11) 2 := by
  change Span c.text (c.base + 26#64 + 4#64) 2
  have off : c.base + 26#64 + 4#64 = c.base + BitVec.ofNat 64 30 := BitVec.add_assoc _ _ _
  rw [off]
  exact code_span c.base b.textValid _ _ (by decide)

theorem Entry.resumeEven {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    Sail.BitVec.access (sequential c.base 11) 0 = 0#1 := by
  have even := b.textEven
  change Sail.BitVec.access (c.base + 26#64 + 4#64) 0 = 0#1
  rw [show c.base + 26#64 + 4#64 = c.base + 30#64 from BitVec.add_assoc _ _ _]
  exact VarintLength.RISCV64.aligned_offset c.base even 30 (by decide)

theorem Entry.leafPeer {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) {a : Address}
    (permit : PeerSafe c p a) : QEvent.RISCV64.PeerSafe c.offer p a := by
  have slot : c.writable (c.slot 16) := .inl ⟨2, rfl⟩
  refine ⟨permit.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact permit.2 c.leafText (by simp [Call.regions]) _ (region_contains_offset _ b.leafValid _ hi)
  · intro i hi equal
    apply permit.2 c.frame (by simp [Call.regions]) (c.slot 16 + BitVec.ofNat 64 i) (slotSpan b.frameValid 16 (by decide) i hi)
    exact (b.contiguous _ slot _ hi).trans equal.symm
  · intro i hi
    exact permit.2 c.text (by simp [Call.regions]) _ (b.resumeWithin i hi)
  · intro i hi
    exact permit.2 c.state (by simp [Call.regions]) _ (region_contains_offset _ b.stateValid _ hi)
  · intro i hi
    change p.physical (c.frameBase + BitVec.ofNat 64 i) ≠ a
    rw [← show c.slot 0 = c.frameBase from BitVec.add_zero _]
    exact permit.2 c.frame (by simp [Call.regions]) _ (slotSpan b.frameValid 0 (by omega) i hi)

theorem Entry.leafWritable {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s)
    {a : Address} (fits : c.offer.request.enough) (has : QEvent.RISCV64.Writable c.offer a) :
    c.writable a := by
  have room : c.request.fits := (reservation_fits _ b.layout).mp fits
  cases has with
  | count => exact .inr ⟨room, .inl rfl⟩
  | last => exact .inr ⟨room, .inr ⟨3, rfl⟩⟩
  | size => exact .inr ⟨room, .inr ⟨0, by
      change c.queue (reservation c.request).offset = c.queue ((reservation c.request).offset + 0)
      simp⟩⟩
  | kind => exact .inr ⟨room, .inr ⟨1, rfl⟩⟩
  | output => exact .inl ⟨2, rfl⟩

private theorem leafReadable {c : Call} {a : Address} {n : Nat} (has : QEvent.RISCV64.Readable c.offer a n) :
    n = 8 ∧ c.readable a := by
  cases has with
  | kind =>
    change 8 = 8 ∧ c.readable c.frameBase
    rw [← show c.slot 0 = c.frameBase from BitVec.add_zero _]
    exact ⟨rfl, .inl ⟨0, rfl⟩⟩
  | size => exact ⟨rfl, .inl ⟨1, rfl⟩⟩
  | extent => exact ⟨rfl, .inr (.inr (.inl rfl))⟩
  | count => exact ⟨rfl, .inr (.inr (.inr rfl))⟩

theorem Entry.leafBoundary {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    (stable : Stable p s t) (q0 : t.regs.get? .x10 = some c.events)
    (q1 : t.regs.get? .x11 = some c.frameBase) (q2 : t.regs.get? .x12 = some (c.slot 16))
    (kindWord : mappedBytes (p.view t) c.frameBase 8 = kind)
    (sizeWord : mappedBytes (p.view t) (c.slot 8) 8 = BitVec.ofNat 64 size)
    (extentWord : mappedBytes (p.view t) (c.queue 0) 8 = c.request.header.size)
    (countWord : mappedBytes (p.view t) (c.queue 16) 8 = c.request.header.count) :
    QEvent.RISCV64.Boundary c.offer p t := by
  have stackAligned := frame_aligned b.stackAligned b.stackFits
  have frameBound : c.frameBase.toNat + 48 ≤ 2^64 := b.frameValid
  have outSpan := slotSpan (c := c) b.frameValid 16 (n := 8) (by decide)
  have outWrite : c.writable (c.slot 16) := .inl ⟨2, rfl⟩
  have slot0 : c.slot 0 = c.frameBase := BitVec.add_zero _
  have frameat (i : Nat) (hi : i < 16) : c.frame.Contains (c.frameBase + BitVec.ofNat 64 i) :=
    region_contains_offset _ b.frameValid _ (by change i < 48; omega)
  have codeat (i : Nat) (hi : i < QEvent.RISCV64.executableExtent) :
      c.leafText.Contains (leaf c.base + BitVec.ofNat 64 i) :=
    region_contains_offset _ b.leafValid _ hi
  have stateat (i : Nat) (hi : i < c.request.header.size.toNat) : c.state.Contains (c.queue i) :=
    region_contains_offset _ b.stateValid _ hi
  refine {
    layout := reservation_layout c.request b.layout
    codeValid := b.leafValid
    stateValid := b.stateValid
    inputValid := by change c.frameBase.toNat + 16 ≤ 2^64; omega
    outputValid := ?_
    stateReadable := b.stateReadable
    inputReadable := ?_
    initialState := q0
    initialInput := q1
    initialOutput := q2
    kindWord := kindWord
    sizeWord := sizeWord
    extentWord := extentWord
    countWord := countWord
    even := b.leafEven
    returnEven := b.resumeEven
    returnOutside := ?_
    stateAligned := b.stateAligned
    inputAligned := stackAligned
    outputAligned := aligned_offset _ 16 stackAligned (by decide)
    profile := ?_
    fetch := fun u h a n width within => b.fetch u (stable_extend stable h) a n width (.inr within)
    read := ?_
    readUnmasked := ?_
    dataProfile := fun u h => b.dataProfile u (stable_extend stable h)
    write := fun u h a fits has => b.write u (stable_extend stable h) a (b.leafWritable fits has)
    contiguous := fun a fits has => b.contiguous a (b.leafWritable fits has)
    ordinary := fun a fits has => b.ordinary a (b.leafWritable fits has)
    separateStateCode := ?_
    separateStateInput := ?_
    separateStateReturn := ?_
    separateOutputCode := ?_
    separateOutputState := ?_
    separateOutputInput := ?_
    separateOutputReturn := ?_ }
  · change (c.slot 16).toNat + 8 ≤ 2^64
    unfold Call.slot
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (show c.frameBase.toNat + (BitVec.ofNat 64 16).toNat < 2^64 from by change c.frameBase.toNat + 16 < 2^64; omega)]
    change c.frameBase.toNat + 16 + 8 ≤ 2^64
    omega
  · intro i hi
    change p.readable (c.frameBase + BitVec.ofNat 64 i)
    rw [← slot0, frame_slot]
    exact b.stackReadable _ (by omega)
  · intro site listed equal
    have bounds := QEvent.RISCV64.site_bounds listed
    have resume : c.text.Contains c.offer.stop := by
      change c.text.Contains (sequential c.base 11)
      have here := b.resumeWithin 0 (by decide)
      change c.text.Contains (sequential c.base 11 + 0#64) at here
      simpa only [BitVec.add_zero] using here
    have leaf : c.leafText.Contains c.offer.stop := by
      rw [← equal]
      exact codeat _ (by omega)
    exact b.textApart _ resume leaf
  · intro u h
    have grants := b.profile u (stable_extend stable h)
    exact ⟨grants.compressed, grants.noLandingPads⟩
  · intro u h a n has
    obtain ⟨rfl, permitted⟩ := leafReadable has
    exact b.read u (stable_extend stable h) a permitted
  · intro u h a n has
    exact b.unmasked u (stable_extend stable h) a (leafReadable has).2
  · intro i hi j hj equal
    exact b.stateLeaf _ (stateat j hj) _ (codeat i hi) equal.symm
  · intro i hi j hj equal
    exact b.frameState _ (frameat i hi) _ (stateat j hj) equal
  · intro i hi j hj equal
    exact b.stateText _ (stateat j hj) _ (b.resumeWithin i hi) equal.symm
  · intro i hi j hj equal
    exact b.frameLeaf _ (outSpan j hj) _ (codeat i hi) ((b.contiguous _ outWrite _ hj).trans equal.symm)
  · intro i hi j hj equal
    exact b.frameState _ (outSpan j hj) _ (stateat i hi) ((b.contiguous _ outWrite _ hj).trans equal.symm)
  · intro i hi j hj equal
    apply b.injectiveFrame _ _ (frameat i hi) (outSpan j hj) _ (equal.trans (b.contiguous _ outWrite _ hj).symm)
    rw [show c.slot 16 = c.frameBase + BitVec.ofNat 64 16 from rfl, address_offset]
    intro same
    have words := congrArg BitVec.toNat ((BitVec.add_right_inj c.frameBase).mp same)
    simp only [BitVec.toNat_ofNat] at words
    rw [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : 16 + j < 2^64)] at words
    omega
  · intro i hi j hj equal
    exact b.frameText _ (outSpan j hj) _ (b.resumeWithin i hi) ((b.contiguous _ outWrite _ hj).trans equal.symm)

end Libp2p.QReset.RISCV64
