import Proofs.PeerRISCV64Return
import Requirements.PeerRISCV64Equal

noncomputable section

namespace Libp2p.Peer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs mappedBytes_peers region_contains_offset)
open MplexHeader.RISCV64 (Outside)

variable [placement : Placement]

private theorem observed_peers (base : Address) (i : Fin 28) (s : Machine) (writes : List Peer) :
    observed base i (applyPeerWrites s writes) = observed base i s := by
  simp only [observed, applyPeerWrites_regs]

private theorem wrapper_not_return {c : Call} {p : Mapping} {s t u : Machine} (b : Boundary c p s)
    {i : Fin 28} (fetched : fetchedStep c.base i t u) : t.regs.get? .PC ≠ some c.caller := by
  have bounds := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  have apart := code_span c.base b.textValid (siteAt i).offset 2 (by omega)
  have inside := apart 0 (by decide)
  change c.text.Contains (sitePC c.base i + 0#64) at inside
  rw [BitVec.add_zero] at inside
  intro returned
  have same := Option.some.inj (fetched.1.symm.trans returned)
  exact b.callerAway.1 (same ▸ inside)

private theorem leaf_not_return {c : Call} {p : Mapping} {s t u : Machine} (b : Boundary c p s)
    {e : Slot.RISCV64.Observation} (checked : Slot.RISCV64.Step (leafCall c).base (leafCall c).stop e t u) :
    t.regs.get? .PC ≠ some c.caller := by
  obtain ⟨site, listed, _, pc, _, _, _, _⟩ := checked.site
  have bounds := (Slot.RISCV64.site_bounds listed).1
  have inside : c.leafText.Contains ((leafCall c).base + BitVec.ofNat 64 site.offset) :=
    region_contains_offset _ b.leafTextValid _ (by change site.offset < Slot.RISCV64.executableExtent; omega)
  intro returned
  have same := Option.some.inj (pc.symm.trans returned)
  exact b.callerAway.2 (same ▸ inside)

theorem leaf_peer {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s)
    {a : Address} (safe : PeerSafe c p a) : Slot.RISCV64.PeerSafe (leafCall c) p a := by
  refine ⟨safe.1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact safe.2 c.leafText (by simp [Call.loans]) _
      (region_contains_offset _ b.leafTextValid i hi)
  · intro addr read i hi
    rcases leaf_read_region b read with input | frame | state
    · exact safe.2 c.arg (by simp [Call.loans]) _ (input i hi)
    · exact safe.2 c.frame (by simp [Call.loans]) _ (frame i hi)
    · exact safe.2 c.state (by simp [Call.loans]) _ (state i hi)
  · intro i hi
    have avoid := safe.2 c.frame (by simp [Call.loans]) _ (b.frameSpan (c.slotWord 5) i hi)
    exact fun clash => avoid ((b.contiguous c.temporary (.inl (c.slotWord 5)) i hi).trans clash.symm)
  · intro i hi
    exact safe.2 c.text (by simp [Call.loans]) _ (resume_span b i hi)

theorem Prefix.asClosed {c : Call} {p : Mapping} {s a b t : Machine} {is : List (Fin 28)}
    {events : List Event} (boundary : Boundary c p s) (edges : Prefix c p is a b)
    (tail : ClosedExecution c p events b t) :
    ClosedExecution c p (is.map Event.wrapper ++ events) a t := by
  induction edges with
  | nil => exact tail
  | cons edge _ ih =>
    refine .step (fun writes safe => ?_) (ih tail)
    have fetched := edge.2 writes safe
    exact .wrapper (wrapper_not_return boundary fetched) fetched
      ((observed_peers _ _ _ writes).trans edge.1)

theorem liftLeaf {c : Call} {p : Mapping} {s a b t : Machine} {events : List Slot.RISCV64.Observation}
    {tail : List Event} (boundary : Boundary c p s)
    (leaf : Slot.RISCV64.ClosedExecution (leafCall c).base (leafCall c).stop
      (Slot.RISCV64.PeerSafe (leafCall c) p) a events b)
    (wrapper : ClosedExecution c p tail b t) :
    ClosedExecution c p (events.map Event.leaf ++ tail) a t := by
  induction leaf with
  | done => exact wrapper
  | next step _ ih =>
    refine .step (fun writes safe => ?_) (ih wrapper)
    have taken := step writes (fun w hw => leaf_peer boundary (safe w hw))
    exact .leaf (leaf_not_return boundary taken) taken

theorem ClosedExecution.serial {c : Call} {p : Mapping} {a b : Machine} {events : List Event}
    (run : ClosedExecution c p events a b) : Retires c events a b := by
  induction run with
  | done s atCaller => exact .done s atCaller
  | step edge _ ih => exact .step (edge [] (by simp)) ih

theorem ClosedExecution.peers {c : Call} {p : Mapping} {a b : Machine} {events : List Event}
    (run : ClosedExecution c p events a b) (writes : List Peer)
    (allowed : ∀ w ∈ writes, PeerSafe c p w.1) :
    ClosedExecution c p events (applyPeerWrites a writes) (applyPeerWrites b writes) := by
  induction run with
  | done s atCaller => exact .done _ (by simpa only [applyPeerWrites_regs] using atCaller)
  | step edge _ ih =>
    refine .step (fun later permits => ?_) ih
    have combined : ∀ w ∈ writes ++ later, PeerSafe c p w.1 := by
      intro w member
      exact (List.mem_append.mp member).elim (allowed w) (permits w)
    simpa only [Slot.RISCV64.applyPeerWrites_append] using edge (writes ++ later) combined

theorem ClosedExecution.schedule {c : Call} {p : Mapping} {a b : Machine} {events : List Event}
    (run : ClosedExecution c p events a b) (slots : List (List Peer))
    (size : slots.length = events.length + 1) (allowed : ∀ w ∈ slots.flatten, PeerSafe c p w.1) :
    Interleaves c p a events slots (applyPeerWrites b slots.flatten) := by
  induction events generalizing a b slots with
  | nil =>
    cases run with
    | done s atCaller =>
      cases slots with
      | nil => simp at size
      | cons first rest =>
        have tailNil : rest = [] := by cases rest <;> simp_all
        subst rest
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at allowed ⊢
        exact .done _ atCaller first allowed
  | cons event events ih =>
    cases run with
    | step edge tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = events.length + 1 := by simpa using size
        have firstAllowed : ∀ w ∈ first, PeerSafe c p w.1 := by
          intro w member
          exact allowed w (by simp [member])
        have laterAllowed : ∀ w ∈ later.flatten, PeerSafe c p w.1 := by
          intro w member
          exact allowed w (by simp [member])
        have rest := ih (tail.peers first firstAllowed) later laterSize laterAllowed
        simp only [List.flatten_cons, Slot.RISCV64.applyPeerWrites_append]
        exact .step (edge first firstAllowed) firstAllowed rest

theorem leafTrace_eq {c : Call} {p q : Mapping} {s t : Machine}
    (handle : (leafCall c).handle p s = (leafCall c).handle q t)
    (header : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table →
      (leafCall c).header p s = (leafCall c).header q t) :
    leafTrace c p s = leafTrace c q t := by
  have path : Slot.RISCV64.path (leafCall c) p s = Slot.RISCV64.path (leafCall c) q t := by
    unfold Slot.RISCV64.path
    rw [← handle]
    split
    · rename_i inRange
      rw [header inRange]
    · rfl
  simp only [leafTrace, path]
  apply List.map_congr_left
  intro i _
  unfold Slot.RISCV64.expectedEvent
  rw [handle]

theorem traced_execution {c : Call} {p : Mapping} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c p (trace c p s) s final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧
      mappedBytes (p.view final) c.output 8 = result c p s ∧ Outside p s final [c.frame, c.out] := by
  obtain ⟨called, _, final, setup, leaf, finish, stable, pc, link, stack, status, value, prepared, frame⟩ :=
    serial entry.1 entry.2
  have handle : (leafCall c).handle p s = (leafCall c).handle p called :=
    (protectedWord entry.1.argumentSpan entry.1.frameInput entry.1.outputInput prepared).symm
  have header (inRange : Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table) :
      (leafCall c).header p s = (leafCall c).header p called := by
    let offset := Slot.offsetWord (leafCall c).table ((leafCall c).handle p s)
    obtain ⟨off, fit, _, exactOffset⟩ := Slot.indexed_offset (leafCall c).table
      (valid_slot entry.1.geometry) ((leafCall c).handle p s) inRange
    have state : Span c.state ((leafCall c).state + offset) 8 := by
      intro i hi
      change c.state.Contains (c.node + offset + BitVec.ofNat 64 i)
      rw [show offset = BitVec.ofNat 64 off from exactOffset, VarintLength.RISCV64.address_offset]
      exact region_contains_offset _ entry.1.stateValid _ (by change off + i < c.extent; change off + 8 ≤ c.extent at fit; omega)
    unfold Slot.RISCV64.Call.header
    rw [← handle]
    exact (protectedWord state entry.1.frameState entry.1.outputState prepared).symm
  have last := finish.asClosed entry.1 (.done _ pc)
  rw [List.append_nil] at last
  have full := setup.asClosed entry.1 (liftLeaf entry.1 leaf last)
  refine ⟨final, ?_, stable, pc, link, stack, status, value, frame⟩
  rw [trace, leafTrace_eq handle header]
  simpa only [leafTrace, beforeCall, afterCall, List.append_assoc] using full

end Libp2p.Peer.RISCV64
