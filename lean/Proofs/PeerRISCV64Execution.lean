import Proofs.PeerRISCV64Call

noncomputable section

namespace Libp2p.Peer.RISCV64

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

theorem callee_value {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (frame : Outside p s t [c.frame, c.out]) :
    (leafCall c).result p t = c.raw := by
  change BitVec.ofNat 64 (Slot.lookup (slotTable c.geometry)
    (fun offset => mappedBytes (p.view t) (c.node + BitVec.ofNat 64 offset) 8)
    (mappedBytes (p.view t) c.input 8)) = _
  rw [protectedWord b.argumentSpan b.frameInput b.outputInput frame, b.initialRaw, rawResult]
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
theorem finished {base stop : Address} {s t : Machine} {safe : Address → Prop}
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
    (output : returned.mem = (patchWord called (p.physical c.temporary) c.raw).mem) :
    Active c p s returned 14 ∧ mappedBytes (p.view returned) c.returnSlot 8 = c.caller ∧
      mappedBytes (p.view returned) (c.slot 3) 8 = c.node ∧
      mappedBytes (p.view returned) (c.slot 4) 8 = c.output ∧
      mappedBytes (p.view returned) c.temporary 8 = c.raw ∧
      Outside p called returned [c.frame, c.out] := by
  have inside : c.frameWord c.temporary := c.slotWord 5
  have whole := (b.patchLoaded loaded inside c.raw).memory output
  let write := storeAdvanced p c.base 14 called c.temporary c.raw
  have memory : returned.mem = write.mem := output
  have view : p.view returned = p.view write := by simp only [Placement.view, memory]
  have framePatch : Outside p called returned [c.frame, c.out] :=
    (b.frameWrite (t := called) inside 14 c.raw).trans (Outside.same memory)
  refine ⟨⟨stable, whole, pc.trans (congrArg some (return_site c)), stack⟩, ?_, ?_, ?_, ?_, framePatch⟩
  · rw [view]
    exact (b.otherSlot (i := 7) (j := 5) (by decide) 14 c.raw).trans words.link
  · rw [view]
    exact (b.otherSlot (i := 3) (j := 5) (by decide) 14 c.raw).trans words.node
  · rw [view]
    exact (b.otherSlot (i := 4) (j := 5) (by decide) 14 c.raw).trans words.output
  · rw [view]
    exact b.storedSlot 5 14 c.raw

theorem epilogue {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 25)
    (stored : mappedBytes (p.view t) c.returnSlot 8 = c.caller)
    (zero : t.regs.get? .x10 = some 0#64) :
    ∃ final, Prefix c p [25,26,27] t final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = t.mem := by
  let a := advanceRegister c.base 25 t .x1 c.caller
  let d := advanceRegister c.base 26 a .x2 c.stack
  let final := returns c.base c.caller d
  obtain ⟨one, next⟩ := active.load b (r 2) (r 1) .x1 id 56 c.descriptor c.returnSlot c.caller rfl
    (fun m regs => read_x2 m _ (by rw [regs, prepare_read (by decide)]; exact active.stack))
    (.inr (.inr (.inr (.inl ⟨7, rfl⟩)))) rfl (aligned_offset _ 56 (frame_aligned b.stackAligned) (by decide))
    stored ⟨c.frame, by simp [Call.loans], b.frameSpan (c.slotWord 7)⟩
    write_x1 (by decide) (by decide) rfl
    (by simp only [observed, wrapperEvent, active.stack, Option.map_some]) (j := 26) rfl
  have restored : c.descriptor + 64#64 = c.stack := by
    change c.stack - 64#64 + 64#64 = c.stack
    exact BitVec.sub_add_cancel _ _
  have two := b.closeRegister next.stable next.loaded 26 next.pc .x2 c.stack rfl
    (fun u regs _ ready => by
      have ran := stack_leave ready (by rw [regs]; exact next.stack)
      change fetchedStep c.base 26 u (advanceRegister c.base 26 u .x2 (c.descriptor + 64#64)) at ran
      rwa [restored] at ran)
  have stableD := advance_stable next.stable c.base 26 .x2 c.stack rfl
  have prep := stableD.put .nextPC (sequential c.base 27) rfl
  have dPC : d.regs.get? .PC = some (sitePC c.base 27) :=
    (read_put _ _ _).trans (congrArg some (pc_next c.base 26 27 rfl))
  have aLink : a.regs.get? .x1 = some c.caller := advance_known c.base 25 t .x1 c.caller (by decide)
  have link : d.regs.get? .x1 = some c.caller :=
    (advance_other c.base 26 a .x2 .x1 c.stack (by decide) (by decide) (by decide)).trans aLink
  have dStack : d.regs.get? .x2 = some c.stack := advance_known c.base 26 a .x2 c.stack (by decide)
  have dZero : d.regs.get? .x10 = some 0#64 :=
    (advance_other c.base 26 a .x2 .x10 c.stack (by decide) (by decide) (by decide)).trans
      ((advance_other c.base 25 t .x1 .x10 c.caller (by decide) (by decide) (by decide)).trans zero)
  have three : ClosedStep c p 27 d final := by
    refine ⟨rfl, ?_⟩
    intro writes safe
    have loadedD : Loaded c p d := active.loaded.memory rfl
    obtain ⟨stable, _, ready⟩ := b.peerReady stableD loadedD 27 dPC writes safe
    have fromLink : (applyPeerWrites d writes).regs.get? .x1 = some c.caller := by
      simpa only [applyPeerWrites_regs] using link
    have profile := b.profile _ (stable.put .nextPC (sequential c.base 27) rfl)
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

end Libp2p.Peer.RISCV64
