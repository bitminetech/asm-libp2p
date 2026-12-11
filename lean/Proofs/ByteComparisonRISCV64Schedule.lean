import Proofs.ByteComparisonRISCV64Invocation

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D
open Discv5.Baseline
open Libp2p.Copy.RISCV64 (Event applyPeers applyPeers_regs applyPeers_append)

theorem leafScheduleLength {p base target inputs output is events s t}
    (run : ByteEquality.RISCV64.ClosedRun p base target inputs output is events s t) :
    is.length = events.length := by
  induction run with
  | stop => rfl
  | step _ _ ih => simp only [List.length_cons, ih]

inductive Scheduled (p : Placement) (base ra : Address) :
    List (List Peer) → List Event → Machine → Machine → Prop where
  | done {s : Machine} (group : List Peer)
      (returned : (applyPeers s group).regs.get? .PC = some ra) :
      Scheduled p base ra [group] [] s (applyPeers s group)
  | step {i : Index} {is : List (List Peer)} {event : Event} {events : List Event}
      {s t u : Machine} {group : List Peer}
      (outside : sitePC base i ≠ ra)
      (fetched : Fetched base i (applyPeers s group) t)
      (observed : observation base i (applyPeers s group) = event)
      (rest : Scheduled p base ra is events t u) :
      Scheduled p base ra (group :: is) (event :: events) s u
  | leaf {events tail : List Event} {s t u : Machine} {groups remain : List (List Peer)}
      {sites : List ByteEquality.RISCV64.Index}
      (outside : ∀ i : ByteEquality.RISCV64.Index, ByteEquality.RISCV64.sitePC (callee base) i ≠ ra)
      (leaf : ByteEquality.RISCV64.Scheduled (callee base) (sequentialTarget base 20)
        (groups ++ [[]]) sites events s t)
      (rest : Scheduled p base ra remain tail t u) :
      Scheduled p base ra (groups ++ remain) (events ++ tail) s u

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
theorem Certified.schedule {p base job left right out sp ra inputs events s t}
    (run : Certified p base job left right out sp ra inputs events s t)
    (earlier : List Peer) (groups : List (List Peer))
    (size : groups.length = events.length + 1)
    (priorSafe : SafeBatch p base (protectedRegions job sp out inputs) earlier)
    (safe : SafeBatch p base (protectedRegions job sp out inputs) groups.flatten) :
    Scheduled p base ra groups events (applyPeers s earlier)
      (applyPeers t (earlier ++ groups.flatten)) := by
  induction run generalizing earlier groups with
  | done returned =>
    cases groups with
    | nil => simp at size
    | cons group remaining =>
      have empty : remaining = [] := List.length_eq_zero_iff.mp (by simpa using size)
      subst remaining
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, applyPeers_append]
      exact .done group (by rw [applyPeers_regs, applyPeers_regs]; exact returned)
  | @next i tail before mid final outside step rest ih =>
    cases groups with
    | nil => simp at size
    | cons group remaining =>
      have nowSafe : SafeBatch p base (protectedRegions job sp out inputs) group :=
        fun peer included => safe peer (List.mem_append_left _ included)
      have restSafe : SafeBatch p base (protectedRegions job sp out inputs) remaining.flatten :=
        fun peer included => safe peer (List.mem_append_right _ included)
      have joined := priorSafe.append nowSafe
      have same := applyPeers_append before earlier group
      have next := step.replay (earlier ++ group) joined
      rw [same] at next
      have observed := observation_peers before base i (earlier ++ group)
      rw [same] at observed
      have nextSize : remaining.length = tail.length + 1 := by
        simp only [List.length_cons] at size
        omega
      have done := ih (earlier ++ group) remaining nextSize joined restSafe
      rw [List.append_assoc] at done
      exact .step outside next observed done
  | @called tail before callStart callEnd final outside outsideLeaf step leaf closed rest ih =>
    cases groups with
    | nil => simp at size
    | cons group remaining =>
      let leafEvents := ByteEquality.RISCV64.callEvents (callee base) job left right out
        (ByteEquality.RISCV64.readJob p callStart job)
      let leafGroups := remaining.take leafEvents.length
      let tailGroups := remaining.drop leafEvents.length
      have groupSplit : leafGroups ++ tailGroups = remaining := List.take_append_drop _ _
      change remaining.length + 1 = (observation base 20 before :: (leafEvents ++ tail)).length + 1 at size
      have tailSize : tailGroups.length = tail.length + 1 := by
        simp only [List.length_cons, List.length_append] at size
        unfold tailGroups
        rw [List.length_drop]
        omega
      have leafSize : leafGroups.length = leafEvents.length := by
        simp only [List.length_cons, List.length_append] at size
        unfold leafGroups
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have nowSafe : SafeBatch p base (protectedRegions job sp out inputs) group :=
        fun peer included => safe peer (List.mem_append_left _ included)
      have remainingSafe : SafeBatch p base (protectedRegions job sp out inputs) remaining.flatten :=
        fun peer included => safe peer (List.mem_append_right _ included)
      have separate : remaining.flatten = leafGroups.flatten ++ tailGroups.flatten := by
        rw [← groupSplit, List.flatten_append]
      rw [separate] at remainingSafe
      have leafSafe : SafeBatch p base (protectedRegions job sp out inputs) leafGroups.flatten :=
        fun peer included => remainingSafe peer (List.mem_append_left _ included)
      have tailSafe : SafeBatch p base (protectedRegions job sp out inputs) tailGroups.flatten :=
        fun peer included => remainingSafe peer (List.mem_append_right _ included)
      have joined := priorSafe.append nowSafe
      have callFetched := step.replay (earlier ++ group) joined
      rw [applyPeers_append] at callFetched
      have callEvent := observation_peers before base 20 (earlier ++ group)
      rw [applyPeers_append] at callEvent
      have nativeLength : (leafGroups ++ [[]]).length =
          (ByteEquality.RISCV64.callSites (ByteEquality.RISCV64.readJob p callStart job)).length + 1 := by
        rw [List.length_append, leafSize, leafScheduleLength closed]
        rfl
      have nativeSafe : ByteEquality.RISCV64.SafeBatch p (callee base) inputs ⟨out, 8⟩
          (leafGroups ++ [[]]).flatten := by
        simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.nil_append,
          List.append_nil] using leafSafe.forLeaf
      have native := closed.schedule (earlier ++ group) (leafGroups ++ [[]]) nativeLength joined.forLeaf nativeSafe
      rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.nil_append, List.append_nil] at native
      have done := ih ((earlier ++ group) ++ leafGroups.flatten) tailGroups tailSize (joined.append leafSafe) tailSafe
      have middle := Scheduled.leaf (p := p) outsideLeaf native done
      rw [groupSplit] at middle
      have regroup : ((earlier ++ group) ++ leafGroups.flatten) ++ tailGroups.flatten =
          earlier ++ (group :: remaining).flatten := by
        rw [List.flatten_cons, separate]
        simp only [List.append_assoc]
      rw [regroup] at middle
      exact .step outside callFetched callEvent middle

theorem scheduleInvocation {p base job left right out sp ra inputs events s t}
    (run : Certified p base job left right out sp ra inputs events s t)
    (groups : List (List Peer)) (size : groups.length = events.length + 1)
    (safe : SafeBatch p base (protectedRegions job sp out inputs) groups.flatten) :
    Scheduled p base ra groups events s (applyPeers t groups.flatten) := by
  simpa only [Libp2p.Copy.RISCV64.applyPeers_nil, List.nil_append] using
    run.schedule [] groups size (by simp [SafeBatch]) safe

#print axioms scheduleInvocation

end Libp2p.ByteComparison.RISCV64
