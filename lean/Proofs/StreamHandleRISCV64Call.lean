import Proofs.StreamHandleRISCV64Setup
import Proofs.HandleRISCV64
import Proofs.HandleRISCV64Interleavings

noncomputable section

namespace Libp2p.StreamHandle.RISCV64

set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord applyPeerWrites_regs put_peers)

variable [placement : Placement]

theorem return_site (c : Call) : (leafCall c).stop = sitePC c.base 13 :=
  pc_next c.base 12 13 rfl

omit placement in
theorem preserves {p : Mapping} {s t u : Machine}
    (outside : Stable p s t) (callee : Handle.RISCV64.Stable p t u) :
    Stable p s u := by
  refine outside.trans ⟨?_, callee.1.tags, callee.1.effects, callee.1.cycles,
    callee.1.choices, callee.2⟩
  intro reg allowed
  apply callee.1.registers
  cases reg <;> simp_all [volatile, Handle.RISCV64.volatile]

private theorem leaf_readable {c : Call} {a : Address}
    (inside : Handle.RISCV64.Readable (leafCall c) a) : c.readable a := by
  rcases inside with h | h | h | h
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

theorem leaf_read_region {c : Call} {p : Mapping} {s : Machine}
    (b : Boundary c p s) {a : Address} (allowed : Handle.RISCV64.Readable (leafCall c) a) :
    Span c.frame a 8 ∨ Span c.state a 8 := by
  rcases allowed with same | same | same | ⟨i, fit, _, same⟩
  · exact .inl (same.symm ▸ b.frameSpan (.inl rfl))
  · exact .inl (same.symm ▸ b.frameSpan (.inr (.inl rfl)))
  · exact .inl (same.symm ▸ b.frameSpan (.inr (.inr (.inl rfl))))
  · change i + 8 ≤ c.extent at fit
    subst a
    right
    intro j hj
    change c.state.Contains (c.node + BitVec.ofNat 64 i + BitVec.ofNat 64 j)
    rw [address_offset]
    exact region_contains_offset _ b.stateValid _ (by change i + j < c.extent; omega)

theorem resume_span {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) :
    Span c.text (leafCall c).stop 2 := by
  rw [return_site]
  exact code_span c.base b.textValid 38 2 (by decide)

theorem leaf_boundary {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (frames : Stable p s t) (words : SetupWords c p t) :
    Handle.RISCV64.Boundary (leafCall c) p t := by
  have frameStart : c.slot 0 = c.descriptor := BitVec.add_zero _
  have frameFits : (⟨c.descriptor, 24⟩ : Region).Valid := by
    have fit := b.frameValid
    change c.descriptor.toNat + 32 ≤ 2^64 at fit
    change c.descriptor.toNat + 24 ≤ 2^64
    omega
  refine { codeValid := b.leafTextValid
           stateValid := b.stateValid
           outputValid := b.outValid
           descriptorValid := frameFits
           even := b.leafEven
           returnEven := by
             rw [return_site]
             exact VarintLength.RISCV64.aligned_offset c.base b.textEven 38 (by decide)
           returnOutside := ?_
           stateAligned := b.stateAligned
           descriptorAligned := frame_aligned b.stackAligned
           outputAligned := b.outputAligned
           descriptor0 := ?_
           descriptor1 := words.table
           descriptor2 := ?_
           profile := fun u h => b.profile u (preserves frames h)
           fetch := fun u h a n size span => b.fetch u (preserves frames h) a n size (.inr span)
           read := fun u h a allowed => b.read u (preserves frames h) a (leaf_readable allowed)
           readUnmasked := fun u h a allowed => b.readUnmasked u (preserves frames h) a (leaf_readable allowed)
           dataProfile := fun u h => b.dataProfile u (preserves frames h)
           write := fun u h => b.write u (preserves frames h) c.output (.inr rfl)
           contiguous := b.contiguous c.output (.inr rfl)
           ordinaryOutput := b.ordinary c.output (.inr rfl)
           separateCode := ?_
           separateReaders := ?_
           separateReturn := ?_ }
  · intro site listed eq
    have inside := (Handle.RISCV64.site_bounds listed).1
    have leafSpan : c.leafText.Contains ((leafCall c).base + BitVec.ofNat 64 site.offset) :=
      region_contains_offset _ b.leafTextValid _ (by change site.offset < Handle.RISCV64.executableExtent; omega)
    have returned := resume_span b 0 (by decide)
    change c.text.Contains (sequential c.base 12 + 0#64) at returned
    rw [BitVec.add_zero] at returned
    exact b.textLeaf _ returned _ leafSpan (congrArg p.physical eq.symm)
  · change mappedBytes (p.view t) c.descriptor 8 = _
    rw [← frameStart]
    exact words.offset
  · change mappedBytes (p.view t) (c.slot 2) 8 = BitVec.ofNat 64 (Handle.scale c.pick.table.kind)
    rw [leaf_offset_scale c.pick]
    exact words.scale
  · intro i hi j hj conflict
    have code : c.leafText.Contains (c.leafPC + BitVec.ofNat 64 i) :=
      region_contains_offset _ b.leafTextValid i hi
    exact b.outputLeaf _ (b.outputSpan j hj) _ code
      ((b.contiguous c.output (.inr rfl) j hj).trans conflict.symm)
  · intro a allowed i hi j hj conflict
    have out := b.outputSpan j hj
    have hit : p.physical (a + BitVec.ofNat 64 i) = p.physical (c.output + BitVec.ofNat 64 j) :=
      conflict.trans (b.contiguous c.output (.inr rfl) j hj).symm
    rcases leaf_read_region b allowed with frame | header
    · exact b.frameOutput _ (frame i hi) _ out hit
    · exact b.outputState _ out _ (header i hi) hit.symm
  · intro i hi j hj conflict
    exact b.outputText _ (b.outputSpan j hj) _ (resume_span b i hi)
      ((b.contiguous c.output (.inr rfl) j hj).trans conflict.symm)

theorem setup_call {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Active c p s t 11) (words : SetupWords c p t)
    (node : t.regs.get? .x10 = some c.node) :
    let setup := advanceRegister c.base 11 t .x11 c.descriptor
    let called := enterLeaf c.base setup
    Prefix c p [11,12] t called ∧
      Stable p s called ∧ Loaded c p called ∧ SetupWords c p called ∧
      called.regs.get? .PC = some (Handle.RISCV64.sitePC (leafCall c).base 0) ∧
      called.regs.get? .x10 = some c.node ∧ called.regs.get? .x11 = some c.descriptor ∧
      called.regs.get? .x12 = some c.output ∧ called.regs.get? .x1 = some (leafCall c).stop ∧
      called.regs.get? .x2 = some c.descriptor ∧ called.mem = t.mem := by
  let setup := advanceRegister c.base 11 t .x11 c.descriptor
  let called := enterLeaf c.base setup
  have stage : Active c p s setup 12 := a.register .x11 c.descriptor rfl (by decide) rfl
  have prep := stage.stable.put .nextPC (sequential c.base 12) rfl
  have calledFrame : Stable p s called :=
    ((prep.put .nextPC (leaf c.base) rfl).put .x1 (sequential c.base 12) rfl).put .PC _ rfl
  have call : ClosedStep c p 12 setup called := by
    refine ⟨rfl, ?_⟩
    intro writes safe
    obtain ⟨stable, _, ready⟩ := b.peerReady stage.stable stage.loaded 12 stage.pc writes safe
    have run := call_leaf ready ((b.profile _ (stable.put .nextPC (sequential c.base 12) rfl)).1) b.leafTarget
    have commute : enterLeaf c.base (VarintLength.RISCV64.applyPeerWrites setup writes) =
        VarintLength.RISCV64.applyPeerWrites called writes := by
      simp only [called, enterLeaf, prepare_peers, put_peers]
    rw [← commute]
    exact run
  have descriptor := b.closeRegister a.stable a.loaded 11 a.pc .x11 c.descriptor rfl
    (fun _ regs _ ready => prepare_descriptor ready (by rw [regs]; exact a.stack))
  have same : p.view called = p.view t := rfl
  have newWords : SetupWords c p called :=
    ⟨by rw [same]; exact words.offset, by rw [same]; exact words.table,
      by rw [same]; exact words.scale, by rw [same]; exact words.link⟩
  refine ⟨.cons descriptor (.cons call (.nil _)),
    calledFrame, a.loaded.memory rfl, newWords, ?_, ?_, ?_,
    (calledFrame.registers .x12 rfl).trans b.outputPtr, ?_, ?_, rfl⟩
  · change called.regs.get? .PC = some (leaf c.base + 0#64)
    rw [BitVec.add_zero]
    exact read_put _ _ _
  · change called.regs.get? .x10 = _
    simp (disch := decide) only [called, setup, enterLeaf, advanceRegister, prepare, read_put_other]
    exact node
  · change called.regs.get? .x11 = _
    simp (disch := decide) only [called, setup, enterLeaf, advanceRegister, prepare, read_put_other, read_put]
  · change called.regs.get? .x1 = _
    simp (disch := decide) only [called, enterLeaf, read_put_other, read_put, leafCall]
  · change called.regs.get? .x2 = _
    simp (disch := decide) only [called, setup, enterLeaf, advanceRegister, prepare, read_put_other]
    exact a.stack

end Libp2p.StreamHandle.RISCV64
