import Proofs.StreamRISCV64Call

noncomputable section

namespace Libp2p.Stream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x2 write_x1)
open MplexHeader.RISCV64 (Outside mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset applyPeerWrites applyPeerWrites_regs put_peers)
open ShellPollSet.RISCV64 (patchWord_outside)

variable [placement : Placement]

omit placement in
private theorem lookup_congr (table : Slot.Table) (h : Address) (a b : Nat → Address)
    (same : Slot.Handle.index h < table.count → a (Slot.recordOffset table (Slot.Handle.index h)) =
      b (Slot.recordOffset table (Slot.Handle.index h))) :
    Slot.lookup table a h = Slot.lookup table b h := by
  unfold Slot.lookup
  split
  · rename_i inside
    dsimp only
    rw [same inside]
  · rfl

private theorem callee_value {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (frame : Outside p s t [c.frame, c.out]) :
    (leafCall c).result p t = result c p s := by
  change BitVec.ofNat 64 (Slot.lookup (slotTable c.geometry)
    (fun offset => mappedBytes (p.view t) (c.node + BitVec.ofNat 64 offset) 8)
    (mappedBytes (p.view t) c.input 8)) = _
  rw [protectedWord b.argumentSpan b.frameInput b.outputInput frame, result, lookup_eq_slot]
  apply congrArg (BitVec.ofNat 64)
  apply lookup_congr
  intro inside
  let offset := Slot.recordOffset (slotTable c.geometry) (Slot.Handle.index (c.initialWord p s))
  have fit := (Slot.record_range (slotTable c.geometry) (valid_slot b.geometry) inside).2.2.1
  have span : Span c.state (c.node + BitVec.ofNat 64 offset) 8 := by
    intro i hi
    change c.state.Contains (c.node + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)
    rw [VarintLength.RISCV64.address_offset]
    exact region_contains_offset _ b.stateValid _ (by change offset + i < c.extent; change offset + 8 ≤ c.extent at fit; omega)
  exact protectedWord span b.frameState b.outputState frame

omit placement in
private theorem finished {base stop : Address} {s t : Machine} {safe : Address → Prop}
    {events : List Slot.RISCV64.Observation}
    (executed : Slot.RISCV64.ClosedExecution base stop safe s events t) :
    t.regs.get? .PC = some stop := by
  induction executed with
  | done _ returned => exact returned
  | next _ _ ih => exact ih

theorem after_leaf {c : Call} {p : Mapping} {s called returned : Machine}
    (b : Boundary c p s) (stable : Stable p s returned)
    (loaded : Loaded c p called) (words : SetupWords c p called)
    (stack : returned.regs.get? .x2 = some c.descriptor)
    (pc : returned.regs.get? .PC = some (leafCall c).stop)
    (output : returned.mem = (patchWord called (p.physical c.output) (result c p s)).mem) :
    Active c p s returned 12 ∧ mappedBytes (p.view returned) c.returnSlot 8 = c.caller ∧
      mappedBytes (p.view returned) c.output 8 = result c p s ∧
      Outside p called returned [c.frame, c.out] := by
  have patchAway (a : Address) (apart : ∀ i < 8, p.physical a ≠ p.physical c.output + BitVec.ofNat 64 i) :
      (p.view returned).byteAt a = (p.view called).byteAt a := by
    change (returned.mem[(p.physical a).toNat]?).getD 0 = _
    rw [output, patchWord_outside _ _ _ _ apart]
    rfl
  have whole : Loaded c p returned := by
    constructor
    · intro i hi
      rw [patchAway]
      · exact loaded.wrapper i hi
      · intro j hj hit
        have valid : c.text.Contains (c.base + BitVec.ofNat 64 i) :=
          region_contains_offset _ b.textValid i (by rw [image_length] at hi; change i < 40; omega)
        exact b.outputText _ (b.outputSpan j hj) _ valid
          ((b.contiguous _ (.inr rfl) j hj).trans hit.symm)
    · intro i hi
      rw [patchAway]
      · exact loaded.leaf i hi
      · intro j hj hit
        have extent : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
        have valid : c.leafText.Contains (c.leafPC + BitVec.ofNat 64 i) :=
          region_contains_offset _ b.leafTextValid i (by change i < Slot.RISCV64.executableExtent; omega)
        exact b.outputLeaf _ (b.outputSpan j hj) _ valid
          ((b.contiguous _ (.inr rfl) j hj).trans hit.symm)
  have framePatch : Outside p called returned [c.frame, c.out] := by
    have old := VarintPut.RISCV64.Frame.refl p c.out called
    have wrote := old.patchWord c.output (result c p s) b.outputSpan
      (b.contiguous _ (.inr rfl)) (fun j hj => (b.contiguous _ (.inr rfl) j hj).symm ▸ b.ordinary _ (.inr rfl) j hj)
    intro physical avoid
    rw [output]
    exact wrote.outside physical (avoid c.out (by simp))
  have view : p.view returned = p.view (patchWord called (p.physical c.output) (result c p s)) := by
    simp only [Discv5.RISCV64.LinuxRAM.Placement.view, output]
  refine ⟨⟨stable, whole, pc.trans (congrArg some (return_site c)), stack⟩, ?_, ?_, framePatch⟩
  · rw [view]
    refine (mapped_outside_word p called _ _ _ ?_).trans words.link
    intro i hi j hj hit
    exact b.frameOutput _ (b.frameSpan (Or.inr (Or.inr (Or.inr rfl))) i hi) _ (b.outputSpan j hj)
      (hit.trans (b.contiguous _ (.inr rfl) j hj).symm)
  · rw [view]
    exact mapped_saved_word p called _ _ (b.contiguous _ (.inr rfl))

theorem epilogue {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 12)
    (stored : mappedBytes (p.view t) c.returnSlot 8 = c.caller)
    (zero : t.regs.get? .x10 = some 0#64) :
    ∃ final, Prefix c p [12,13,14] t final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = t.mem := by
  let a := advanceRegister c.base 12 t .x1 c.caller
  let d := advanceRegister c.base 13 a .x2 c.stack
  let final := returns c.base c.caller d
  obtain ⟨one, next⟩ := active.load b (r 2) (r 1) .x1 id 24 c.descriptor c.returnSlot c.caller rfl
    (fun m regs => read_x2 m _ (by rw [regs, prepare_read (by decide)]; exact active.stack))
    (.inr (.inr (.inr (.inl rfl)))) rfl (aligned_offset _ 24 (frame_aligned b.stackAligned) (by decide))
    stored ⟨c.frame, by simp [Call.loans], b.frameSpan (.inr (.inr (.inr rfl)))⟩
    write_x1 (by decide) (by decide) rfl
    (by simp only [observed, wrapperEvent, active.stack, Option.map_some]) (j := 13) rfl
  have restored : c.descriptor + 32#64 = c.stack := by
    change c.stack + (-32#64) + 32#64 = c.stack
    rw [BitVec.add_assoc, show -32#64 + 32#64 = 0#64 by decide, BitVec.add_zero]
  have two := b.closeRegister next.stable next.loaded 13 next.pc .x2 c.stack rfl
    (fun u regs _ ready => by
      have ran := stack_leave ready (by rw [regs]; exact next.stack)
      change fetchedStep c.base 13 u (advanceRegister c.base 13 u .x2 (c.descriptor + 32#64)) at ran
      rwa [restored] at ran)
  have stableD := advance_stable next.stable c.base 13 .x2 c.stack rfl
  have prep := stableD.put .nextPC (sequential c.base 14) rfl
  have dPC : d.regs.get? .PC = some (sitePC c.base 14) :=
    (read_put _ _ _).trans (congrArg some (pc_next c.base 13 14 rfl))
  have aLink : a.regs.get? .x1 = some c.caller := advance_known c.base 12 t .x1 c.caller (by decide)
  have link : d.regs.get? .x1 = some c.caller :=
    (advance_other c.base 13 a .x2 .x1 c.stack (by decide) (by decide) (by decide)).trans aLink
  have dStack : d.regs.get? .x2 = some c.stack := advance_known c.base 13 a .x2 c.stack (by decide)
  have dZero : d.regs.get? .x10 = some 0#64 :=
    (advance_other c.base 13 a .x2 .x10 c.stack (by decide) (by decide) (by decide)).trans
      ((advance_other c.base 12 t .x1 .x10 c.caller (by decide) (by decide) (by decide)).trans zero)
  have three : ClosedStep c p 14 d final := by
    refine ⟨rfl, ?_⟩
    intro writes safe
    have loadedD : Loaded c p d := active.loaded.memory rfl
    obtain ⟨stable, _, ready⟩ := b.peerReady stableD loadedD 14 dPC writes safe
    have fromLink : (applyPeerWrites d writes).regs.get? .x1 = some c.caller := by
      simpa only [applyPeerWrites_regs] using link
    have profile := b.profile _ (stable.put .nextPC (sequential c.base 14) rfl)
    have ran := return_to_caller ready fromLink b.callerTarget profile.1 profile.2.1
    have commute : returns c.base c.caller (applyPeerWrites d writes) = applyPeerWrites final writes := by
      simp only [final, returns, prepare_peers, put_peers]
    rw [← commute]
    exact ran
  refine ⟨final, .cons one (.cons two (.cons three (.nil _))),
    (prep.put .nextPC c.caller rfl).put .PC c.caller rfl, read_put _ _ _, ?_, ?_, ?_, rfl⟩
  · change final.regs.get? .x1 = _
    simpa (disch := decide) only [final, returns, prepare, read_put_other] using link
  · change final.regs.get? .x2 = _
    simpa (disch := decide) only [final, returns, prepare, read_put_other] using dStack
  · change final.regs.get? .x10 = _
    simpa (disch := decide) only [final, returns, prepare, read_put_other] using dZero

theorem serial {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) (loaded : Loaded c p s) :
    ∃ called returned final, Prefix c p [0,1,2,3,4,5,6,7,8,9,10,11] s called ∧
      Slot.RISCV64.ClosedExecution (leafCall c).base (leafCall c).stop
        (Slot.RISCV64.PeerSafe (leafCall c) p) called
        ((Slot.RISCV64.path (leafCall c) p called).map (Slot.RISCV64.expectedEvent (leafCall c) p called)) returned ∧
      Prefix c p [12,13,14] returned final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧
      mappedBytes (p.view final) c.output 8 = result c p s ∧
      Outside p s called [c.frame, c.out] ∧ Outside p s final [c.frame, c.out] := by
  obtain ⟨d, pre, active, node, desc, arg, out, words, frameD⟩ := make_descriptor b loaded
  obtain ⟨enter, stableCall, pc, rs, rd, ri, ro, rl, sp⟩ := setup_call b active node desc arg out
  let called := enterLeaf c.base d
  have callMem : called.mem = d.mem := rfl
  have loadedCall : Loaded c p called := active.loaded.memory callMem
  have sameView : p.view called = p.view d := by
    simp only [Discv5.RISCV64.LinuxRAM.Placement.view, callMem]
  have newWords : SetupWords c p called := by
    constructor <;> rw [sameView]
    · exact words.start
    · exact words.count
    · exact words.stride
    · exact words.link
  have frame : Outside p s called [c.frame, c.out] := frameD.trans (Outside.same callMem)
  obtain ⟨returned, run, stableReturn, zero, memory⟩ :=
    Slot.RISCV64.closed_refinement (leaf_boundary b stableCall newWords) loadedCall.leaf pc rs rd ri ro rl
  have stack : returned.regs.get? .x2 = some c.descriptor :=
    (stableReturn.1.registers .x2 rfl).trans sp
  have exactMemory := memory
  rw [callee_value b frame] at exactMemory
  obtain ⟨returning, saved, written, finalFrame⟩ :=
    after_leaf b (preserves stableCall stableReturn) loadedCall newWords stack (finished run) exactMemory
  obtain ⟨final, suffix, stableFinal, retPC, retLink, retStack, status, finalMem⟩ :=
    epilogue b returning saved zero
  refine ⟨called, returned, final, pre.append (.cons enter (.nil _)), run, suffix, stableFinal,
    retPC, retLink, retStack, status, ?_, frame, (frame.trans finalFrame).trans (Outside.same finalMem)⟩
  have same : p.view final = p.view returned := by
    simp only [Discv5.RISCV64.LinuxRAM.Placement.view, finalMem]
  rw [same]
  exact written

end Libp2p.Stream.RISCV64
