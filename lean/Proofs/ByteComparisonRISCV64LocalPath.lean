import Proofs.ByteComparisonRISCV64LocalMemory

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D
open Discv5.Baseline
open Libp2p.Copy.RISCV64 (Event applyPeers applyPeers_regs applyPeers_append)

inductive Path (base : Address) : List Index → Machine → Machine → Prop where
  | done (s : Machine) : Path base [] s s
  | step {i : Index} {is : List Index} {s t u : Machine} :
    Fetched base i s t → Path base is t u → Path base (i :: is) s u

inductive LocalPath (p : Placement) (base : Address) (regions : List Region) :
    List Index → List Event → Machine → Machine → Prop where
  | done (s : Machine) : LocalPath p base regions [] [] s s
  | step {i : Index} {is : List Index} {events : List Event} {s t u : Machine} :
    LocalAt p base regions i s t → LocalPath p base regions is events t u →
      LocalPath p base regions (i :: is) (observation base i s :: events) s u

theorem LocalPath.path {p : Placement} {base : Address} {regions : List Region}
    {is : List Index} {events : List Event} {s t : Machine}
    (run : LocalPath p base regions is events s t) : Path base is s t := by
  induction run with
  | done => exact .done _
  | step one _ ih => exact .step one.fetched ih

theorem LocalPath.length_eq {p : Placement} {base : Address} {regions : List Region}
    {is : List Index} {events : List Event} {s t : Machine}
    (run : LocalPath p base regions is events s t) : events.length = is.length := by
  induction run with
  | done => rfl
  | step _ _ ih => simp only [List.length_cons, ih]

theorem LocalPath.append {p : Placement} {base : Address} {regions : List Region}
    {is js : List Index} {events tail : List Event} {s t u : Machine}
    (one : LocalPath p base regions is events s t)
    (two : LocalPath p base regions js tail t u) :
    LocalPath p base regions (is ++ js) (events ++ tail) s u := by
  induction one with
  | done => exact two
  | step one _ ih => exact .step one (ih two)

theorem SafeBatch.append {p : Placement} {base : Address} {regions : List Region} {a b : List Peer}
    (one : SafeBatch p base regions a) (two : SafeBatch p base regions b) :
    SafeBatch p base regions (a ++ b) := by
  intro peer included
  rcases List.mem_append.mp included with h | h
  · exact one _ h
  · exact two _ h

inductive ScheduledPath (base : Address) : List (List Peer) → List Event → Machine → Machine → Prop where
  | done (s : Machine) : ScheduledPath base [] [] s s
  | step {i : Index} {events : List Event} {s t u : Machine}
      {batch : List Peer} {rest : List (List Peer)} {event : Event} :
    Fetched base i (applyPeers s batch) t → observation base i (applyPeers s batch) = event →
    ScheduledPath base rest events t u → ScheduledPath base (batch :: rest) (event :: events) s u

theorem LocalPath.schedule {p : Placement} {base : Address} {regions : List Region}
    {is : List Index} {events : List Event} {s t : Machine}
    (run : LocalPath p base regions is events s t) (earlier : List Peer) (groups : List (List Peer))
    (size : groups.length = events.length) (priorSafe : SafeBatch p base regions earlier)
    (safe : SafeBatch p base regions groups.flatten) :
    ScheduledPath base groups events (applyPeers s earlier) (applyPeers t (earlier ++ groups.flatten)) := by
  induction run generalizing earlier groups with
  | done state =>
    have empty := List.length_eq_zero_iff.mp size
    subst groups
    simpa only [List.flatten_nil, List.append_nil] using ScheduledPath.done (applyPeers state earlier)
  | @step i is events s mid t one _ ih =>
    cases groups with
    | nil => simp at size
    | cons group groups =>
      have nowSafe : SafeBatch p base regions group :=
        fun peer included => safe peer (List.mem_append_left _ included)
      have restSafe : SafeBatch p base regions groups.flatten :=
        fun peer included => safe peer (List.mem_append_right _ included)
      have joined := priorSafe.append nowSafe
      have same : applyPeers (applyPeers s earlier) group = applyPeers s (earlier ++ group) :=
        (applyPeers_append s earlier group).symm
      have next := one.replay (earlier ++ group) joined
      rw [← same] at next
      have event := observation_peers s base i (earlier ++ group)
      rw [← same] at event
      have size' : groups.length = events.length := Nat.succ.inj size
      have tail := ih (earlier ++ group) groups size' joined restSafe
      rw [List.append_assoc] at tail
      exact .step next event tail

end Libp2p.ByteComparison.RISCV64
