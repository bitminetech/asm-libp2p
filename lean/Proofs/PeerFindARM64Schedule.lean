import Proofs.PeerFindARM64Locality
import Requirements.PeerFindARM64Policy

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append write64_commute_patch)
open Copy.ARM64 (Peer Spares disjoint)
open ByteEquality.ARM64 (DataAccess)

private theorem comparisonPath {base : Address} {es rest s t u}
    (run : ByteComparison.ARM64.Path (compareAt base) es s t)
    (tail : Path base rest t u) : Path base (es ++ rest) s u := by
  induction run with
  | done => exact tail
  | next one _ ih => exact .next (.comparison one) (ih tail)

theorem Run.path {base : Address} {events s t} (run : Run base events s t) :
    Path base events s t := by
  induction run with
  | done => exact .done _
  | wrapper i pc live loaded grant _ ih => exact .next (.wrapper i pc live loaded grant) ih
  | comparator _ _ inner _ ih => exact comparisonPath inner.path ih

theorem ObservedStep.patch {base : Address} {e s t} (one : ObservedStep base e s t)
    {peer : Address} (v : BitVec 8) (away : Spares peer e) :
    ObservedStep base e (patchState s peer v) (patchState t peer v) := by
  cases one with
  | comparison inner => exact .comparison (inner.patch v away)
  | wrapper i pc live loaded grant =>
    have fetch : (program base).fetchMem (patchState s peer v).mem (patchState s peer v).pc =
        some instructions[i.val]! :=
      (ByteEquality.ARM64.fetchPatch base s peer v away.1).trans loaded
    have grant' := patch_granted s peer v _ grant away.2
    have replay := ObservedStep.wrapper (s := patchState s peer v) i pc live fetch grant'
    rw [access_patch,instruction_effect base i _ grant',effect_patch s peer v i away.2] at replay
    rw [instruction_effect base i _ grant]
    exact replay

theorem Path.patch {base : Address} {events s t} (run : Path base events s t)
    {peer : Address} (v : BitVec 8) (away : ∀ e ∈ events, Spares peer e) :
    Path base events (patchState s peer v) (patchState t peer v) := by
  induction run with
  | done => exact .done _
  | next one _ ih =>
    exact .next (one.patch v (away _ List.mem_cons_self))
      (ih fun e member => away e (List.mem_cons_of_mem _ member))

theorem Path.patches {base : Address} {events s t} (run : Path base events s t) (writes : List Peer)
    (away : ∀ w ∈ writes, ∀ e ∈ events, Spares w.1 e) :
    Path base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w ws ih =>
    exact ih (run.patch w.2 (away w List.mem_cons_self))
      (fun x member => away x (List.mem_cons_of_mem _ member))

theorem Path.schedule {base : Address} {events s t} (run : Path base events s t)
    (slots : List (List Peer)) (size : slots.length = events.length + 1)
    (away : ∀ w ∈ slots.flatten, ∀ e ∈ events, Spares w.1 e) :
    Scheduled base slots events s (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at size
    | cons first tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using size)
      subst tail
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using
        (Scheduled.done (base := base) s first)
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have firstAway : ∀ w ∈ first, ∀ e ∈ event :: rest, Spares w.1 e := by
        intro w member
        exact away w (by simp [member])
      have laterAway : ∀ w ∈ later.flatten, ∀ e ∈ rest, Spares w.1 e := by
        intro w member e eMember
        exact away w (by simp [member]) e (List.mem_cons_of_mem _ eMember)
      have replay := run.patches first firstAway
      cases replay with
      | next actual tail =>
        have laterSteps := ih tail later (by simpa using size) laterAway
        simpa only [List.flatten_cons, applyStateWrites_append] using
          (Scheduled.next first actual laterSteps)


#print axioms Path.schedule
end Libp2p.PeerFind.ARM64
