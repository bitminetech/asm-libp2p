import Proofs.PeerRISCV64Setup
import Proofs.SlotRISCV64
import Proofs.SlotRISCV64Interleavings

noncomputable section

namespace Libp2p.Peer.RISCV64

set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Slot.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord applyPeerWrites_regs put_peers)

variable [placement : Placement]

theorem return_site (c : Call) : (leafCall c).stop = sitePC c.base 14 :=
  pc_next c.base 13 14 rfl

omit placement in
theorem preserves {p : Mapping} {s t u : Machine}
    (outside : Stable p s t) (callee : Slot.RISCV64.Stable p t u) :
    Stable p s u := by
  refine outside.trans ⟨?_, callee.1.tags, callee.1.effects, callee.1.cycles,
    callee.1.choices, callee.2⟩
  intro reg allowed
  apply callee.1.registers
  cases reg <;> simp_all [volatile, Slot.RISCV64.volatile]

private theorem leaf_readable {c : Call} {a : Address}
    (inside : Slot.RISCV64.Readable (leafCall c) a) : c.readable a := by
  rcases inside with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inr (.inr (.inl ⟨0, h.trans (BitVec.add_zero _).symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨1, h⟩)))
  · exact .inr (.inr (.inr (.inl ⟨2, h⟩)))
  · exact .inr (.inr (.inr (.inr h)))

theorem leaf_read_region {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) {a : Address} (allowed : Slot.RISCV64.Readable (leafCall c) a) :
    Span c.arg a 8 ∨ Span c.frame a 8 ∨ Span c.state a 8 := by
  rcases allowed with same | same | same | same | ⟨i, fit, _, same⟩
  · exact .inl (same.symm ▸ b.argumentSpan)
  · exact .inr (.inl (same.symm ▸ b.frameSpan ⟨0, (BitVec.add_zero _).symm⟩))
  · exact .inr (.inl (same.symm ▸ b.frameSpan ⟨1, rfl⟩))
  · exact .inr (.inl (same.symm ▸ b.frameSpan ⟨2, rfl⟩))
  · change i + 8 ≤ c.extent at fit
    subst a
    refine .inr (.inr ?_)
    intro j hj
    change c.state.Contains (c.node + BitVec.ofNat 64 i + BitVec.ofNat 64 j)
    rw [address_offset]
    exact region_contains_offset _ b.stateValid _ (by change i + j < c.extent; omega)

theorem resume_span {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    Span c.text (leafCall c).stop 2 := by
  rw [return_site]
  exact code_span c.base b.textValid 36 2 (by decide)

theorem leaf_boundary {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (frames : Stable p s t) (words : SetupWords c p t) :
    Slot.RISCV64.Boundary (leafCall c) p t := by
  have frameStart : c.slot 0 = c.descriptor := BitVec.add_zero _
  have frameFits : (⟨c.descriptor, 24⟩ : Region).Valid := by
    have fit := b.frameValid
    change c.descriptor.toNat + 64 ≤ 2^64 at fit
    change c.descriptor.toNat + 24 ≤ 2^64
    omega
  have tmp : c.frameWord c.temporary := c.slotWord 5
  have tempSpan := b.frameSpan tmp
  have aligned := c.slotAligned b.stackAligned 5
  have tempFits : (⟨c.temporary, 8⟩ : Region).Valid := by
    have fit := b.frameValid
    change c.descriptor.toNat + 64 ≤ 2^64 at fit
    change (c.descriptor + 40#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add]
    change (c.descriptor.toNat + 40) % 2^64 + 8 ≤ 2^64
    omega
  refine { valid := valid_slot b.geometry
           codeValid := b.leafTextValid
           stateValid := b.stateValid
           inputValid := b.argValid
           outputValid := tempFits
           descriptorValid := frameFits
           even := b.leafEven
           returnEven := by
             rw [return_site]
             exact VarintLength.RISCV64.aligned_offset c.base b.textEven 36 (by decide)
           returnOutside := ?_
           stateAligned := b.stateAligned
           descriptorAligned := frame_aligned b.stackAligned
           inputAligned := b.inputAligned
           outputAligned := aligned
           descriptor0 := ?_
           descriptor1 := words.count
           descriptor2 := ?_
           profile := fun u h => b.profile u (preserves frames h)
           fetch := fun u h a n size span => b.fetch u (preserves frames h) a n size (.inr span)
           read := fun u h a allowed => b.read u (preserves frames h) a (leaf_readable allowed)
           readUnmasked := fun u h a allowed => b.readUnmasked u (preserves frames h) a (leaf_readable allowed)
           dataProfile := fun u h => b.dataProfile u (preserves frames h)
           write := fun u h => b.write u (preserves frames h) c.temporary (.inl tmp)
           contiguous := b.contiguous c.temporary (.inl tmp)
           ordinaryOutput := b.ordinary c.temporary (.inl tmp)
           separateCode := ?_
           separateReaders := ?_
           separateReturn := ?_ }
  · intro site listed eq
    have inside := (Slot.RISCV64.site_bounds listed).1
    have leafSpan : c.leafText.Contains ((leafCall c).base + BitVec.ofNat 64 site.offset) :=
      region_contains_offset _ b.leafTextValid _ (by change site.offset < Slot.RISCV64.executableExtent; omega)
    have returned := resume_span b 0 (by decide)
    change c.text.Contains (sequential c.base 13 + 0#64) at returned
    rw [BitVec.add_zero] at returned
    exact b.textLeaf _ returned _ leafSpan (congrArg p.physical eq.symm)
  · change mappedBytes (p.view t) c.descriptor 8 = _
    rw [← frameStart]
    exact words.start
  · exact words.stride
  · intro i hi j hj conflict
    have code : c.leafText.Contains (c.leafPC + BitVec.ofNat 64 i) :=
      region_contains_offset _ b.leafTextValid i hi
    exact b.frameLeaf _ (tempSpan j hj) _ code
      ((b.contiguous c.temporary (.inl tmp) j hj).trans conflict.symm)
  · intro a allowed i hi j hj conflict
    have out := tempSpan j hj
    have hit : p.physical (a + BitVec.ofNat 64 i) = p.physical (c.temporary + BitVec.ofNat 64 j) :=
      conflict.trans (b.contiguous c.temporary (.inl tmp) j hj).symm
    rcases allowed with same | same | same | same | index
    · exact b.frameInput _ out _ (same.symm ▸ b.argumentSpan i hi) hit.symm
    · subst a
      exact b.slotsApart (i := 0) (j := 5) (by decide) i hi j hj
        (by simpa only [Call.slot, show (0 : Fin 8).val = 0 from rfl, Nat.mul_zero,
          BitVec.add_zero] using conflict)
    · subst a
      exact b.slotsApart (i := 1) (j := 5) (by decide) i hi j hj conflict
    · subst a
      exact b.slotsApart (i := 2) (j := 5) (by decide) i hi j hj conflict
    · obtain ⟨offset, fits, _, equal⟩ := index
      change offset + 8 ≤ c.extent at fits

      have span : Span c.state a 8 := by
        rw [equal]
        intro k hk
        rw [address_offset]
        exact region_contains_offset _ b.stateValid _ (by change offset+k < c.extent; omega)
      exact b.frameState _ out _ (span i hi) hit.symm
  · intro i hi j hj conflict
    exact b.frameText _ (tempSpan j hj) _ (resume_span b i hi)
      ((b.contiguous c.temporary (.inl tmp) j hj).trans conflict.symm)

theorem setup_call {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 13)
    (node : t.regs.get? .x10 = some c.node) (desc : t.regs.get? .x11 = some c.descriptor)
    (input : t.regs.get? .x12 = some c.input) (output : t.regs.get? .x13 = some c.temporary) :
    let called := enterLeaf c.base t
    ClosedStep c p 13 t called ∧ Stable p s called ∧
      called.regs.get? .PC = some (Slot.RISCV64.sitePC (leafCall c).base 0) ∧
      called.regs.get? .x10 = some c.node ∧ called.regs.get? .x11 = some c.descriptor ∧
      called.regs.get? .x12 = some c.input ∧ called.regs.get? .x13 = some c.temporary ∧
      called.regs.get? .x1 = some (leafCall c).stop ∧ called.regs.get? .x2 = some c.descriptor := by
  let called := enterLeaf c.base t
  have prep := a.stable.put .nextPC (sequential c.base 13) rfl
  have calledFrame : Stable p s called :=
    ((prep.put .nextPC (leaf c.base) rfl).put .x1 (sequential c.base 13) rfl).put .PC _ rfl
  have call : ClosedStep c p 13 t called := by
    refine ⟨rfl, ?_⟩
    intro writes safe
    obtain ⟨stable, _, ready⟩ := b.peerReady a.stable a.loaded 13 a.pc writes safe
    have run := call_leaf ready ((b.profile _ (stable.put .nextPC (sequential c.base 13) rfl)).1) b.leafTarget
    have commute : enterLeaf c.base (VarintLength.RISCV64.applyPeerWrites t writes) =
        VarintLength.RISCV64.applyPeerWrites called writes := by
      simp only [called, enterLeaf, prepare_peers, put_peers]
    rw [← commute]
    exact run
  refine ⟨call, calledFrame, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change called.regs.get? .PC = some (leaf c.base + 0#64)
    rw [BitVec.add_zero]
    exact read_put _ _ _
  · simpa (disch := decide) only [called, enterLeaf, prepare, read_put_other] using node
  · simpa (disch := decide) only [called, enterLeaf, prepare, read_put_other] using desc
  · simpa (disch := decide) only [called, enterLeaf, prepare, read_put_other] using input
  · simpa (disch := decide) only [called, enterLeaf, prepare, read_put_other] using output
  · simp (disch := decide) only [called, enterLeaf, read_put_other, read_put, leafCall]
  · simpa (disch := decide) only [called, enterLeaf, prepare, read_put_other] using a.stack

end Libp2p.Peer.RISCV64
