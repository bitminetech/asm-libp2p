import Proofs.StreamHandleRISCV64Execution
import Requirements.StreamHandleRISCV64Equal

noncomputable section

namespace Libp2p.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs mappedBytes_peers region_contains_offset)
open MplexHeader.RISCV64 (Outside)

variable [placement : Placement]

private theorem observed_peers (base : Address) (i : Fin 16) (s : Machine) (writes : List Peer) :
    observed base i (applyPeerWrites s writes) = observed base i s := by
  simp only [observed, applyPeerWrites_regs]

private theorem wrapper_not_return {c : Call} {p : Mapping} {s t u : Machine} (b : Boundary c p s)
    {i : Fin 16} (fetched : fetchedStep c.base i t u) : t.regs.get? .PC ≠ some c.caller := by
  have bounds := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
  have apart := code_span c.base b.textValid (siteAt i).offset 2 (by omega)
  have inside := apart 0 (by decide)
  change c.text.Contains (sitePC c.base i + 0#64) at inside
  rw [BitVec.add_zero] at inside
  intro returned
  have same := Option.some.inj (fetched.1.symm.trans returned)
  exact b.callerAway.1 (same ▸ inside)

private theorem leaf_not_return {c : Call} {p : Mapping} {s t u : Machine} (b : Boundary c p s)
    {e : Handle.RISCV64.Observation} (checked : Handle.RISCV64.Step (leafCall c).base (leafCall c).stop e t u) :
    t.regs.get? .PC ≠ some c.caller := by
  obtain ⟨site, listed, _, pc, _, _, _, _⟩ := checked.site
  have bounds := (Handle.RISCV64.site_bounds listed).1
  have inside : c.leafText.Contains ((leafCall c).base + BitVec.ofNat 64 site.offset) :=
    region_contains_offset _ b.leafTextValid _ (by change site.offset < Handle.RISCV64.executableExtent; omega)
  intro returned
  have same := Option.some.inj (pc.symm.trans returned)
  exact b.callerAway.2 (same ▸ inside)

theorem leaf_peer {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s)
    {a : Address} (safe : PeerSafe c p a) : Handle.RISCV64.PeerSafe (leafCall c) p a := by
  refine ⟨safe.1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact safe.2 c.leafText (by simp [Call.loans]) _
      (region_contains_offset _ b.leafTextValid i hi)
  · intro addr read i hi
    rcases leaf_read_region b read with frame | state
    · exact safe.2 c.frame (by simp [Call.loans]) _ (frame i hi)
    · exact safe.2 c.state (by simp [Call.loans]) _ (state i hi)
  · intro i hi
    have avoid := safe.2 c.out (by simp [Call.loans]) _ (b.outputSpan i hi)
    exact fun clash => avoid ((b.contiguous c.output (.inr rfl) i hi).trans clash.symm)
  · intro i hi
    exact safe.2 c.text (by simp [Call.loans]) _ (resume_span b i hi)

theorem Prefix.asClosed {c : Call} {p : Mapping} {s a b t : Machine} {is : List (Fin 16)}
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

theorem liftLeaf {c : Call} {p : Mapping} {s a b t : Machine} {events : List Handle.RISCV64.Observation}
    {tail : List Event} (boundary : Boundary c p s)
    (leaf : Handle.RISCV64.ClosedExecution (leafCall c).base (leafCall c).stop
      (Handle.RISCV64.PeerSafe (leafCall c) p) a events b)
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
    simpa only [Handle.RISCV64.applyPeerWrites_append] using edge (writes ++ later) combined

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
        simp only [List.flatten_cons, Handle.RISCV64.applyPeerWrites_append]
        exact .step (edge first firstAllowed) firstAllowed rest

theorem traced_execution {c : Call} {p : Mapping} {s : Machine} (entry : Entry c p s) :
    ∃ final, ClosedExecution c p (trace c) s final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧
      mappedBytes (p.view final) c.output 8 = result c p s ∧ Outside p s final [c.frame, c.out] := by
  obtain ⟨_, _, final, setup, handle, finish, stable, pc, link, stack, status, value, frame⟩ :=
    serial entry.1 entry.2
  have last := finish.asClosed entry.1 (.done _ pc)
  rw [List.append_nil] at last
  have full := setup.asClosed entry.1 (liftLeaf entry.1 handle last)
  refine ⟨final, ?_, stable, pc, link, stack, status, value, frame⟩
  simpa only [trace, beforeCall, afterCall, List.append_assoc] using full

end Libp2p.StreamHandle.RISCV64
