import Proofs.PeerFindRISCV64Locality
import Proofs.PeerFindRISCV64Observation

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs applyPeers_append)

inductive Observed (p : Placement) (base : Address) : List Event → Machine → Machine → Prop where
  | done (s : Machine) : Observed p base [] s s
  | step {i : Index} {tail : List Event} {s t u : Machine}
      (one : fetchedStep base i s t) (rest : Observed p base tail t u) :
      Observed p base (observation base i s :: tail) s u
  | comparator {job left right out : Address} {events tail : List Event} {s t u : Machine}
      (cmp : ByteComparison.RISCV64.Observed p (compareAt base) job left right out
        (resume base) events s t) (rest : Observed p base tail t u) :
      Observed p base (events ++ tail) s u

inductive Scheduled (p : Placement) (base : Address) :
    List (List Peer) → List Event → Machine → Machine → Prop where
  | done (s : Machine) (group : List Peer) : Scheduled p base [group] [] s (applyPeers s group)
  | step {i : Index} {is : List (List Peer)} {event : Event} {events : List Event}
      {s t u : Machine} {group : List Peer}
      (fetched : fetchedStep base i (applyPeers s group) t)
      (observed : observation base i (applyPeers s group) = event)
      (rest : Scheduled p base is events t u) :
      Scheduled p base (group :: is) (event :: events) s u
  | comparator {events tail : List Event} {s t u : Machine} {groups remain : List (List Peer)}
      (cmp : ByteComparison.RISCV64.Scheduled p (compareAt base) (resume base)
        (groups ++ [[]]) events s t)
      (rest : Scheduled p base remain tail t u) :
      Scheduled p base (groups ++ remain) (events ++ tail) s u

def Covers (outer inner : List Region) : Prop :=
  ∀ r ∈ inner, ∀ a, r.Contains a → ∃ q ∈ outer, q.Contains a

inductive Path (p : Placement) (base : Address) (regions : List Region) :
    List Event → Machine → Machine → Prop where
  | done (s : Machine) : Path p base regions [] s s
  | step {i : Index} {tail : List Event} {s t u : Machine}
      (one : LocalAt p base regions i s t) (rest : Path p base regions tail t u) :
      Path p base regions (observation base i s :: tail) s u
  | comparator {job left right out sp : Address} {inputs : List Region}
      {events tail : List Event} {s t u : Machine}
      (cover : Covers regions (ByteComparison.RISCV64.protectedRegions job sp out inputs))
      (cmp : ByteComparison.RISCV64.Certified p (compareAt base) job left right out sp
        (resume base) inputs events s t)
      (rest : Path p base regions tail t u) :
      Path p base regions (events ++ tail) s u

variable {p : Placement} {base : Address} {regions : List Region}
  {s t u : Machine} {events tail : List Event}

theorem Path.append (first : Path p base regions events s t) (last : Path p base regions tail t u) :
    Path p base regions (events ++ tail) s u := by
  induction first with
  | done => exact last
  | step one _ ih => exact .step one (ih last)
  | comparator cover cmp _ ih =>
    rw [List.append_assoc]
    exact .comparator cover cmp (ih last)

theorem Path.observed (path : Path p base regions events s t) : Observed p base events s t := by
  induction path with
  | done => exact .done _
  | step one _ ih => exact .step one.fetched ih
  | comparator _ cmp _ ih => exact .comparator cmp.observed ih

theorem SafeBatch.append {a b : List Peer} (first : SafeBatch p base regions a)
    (last : SafeBatch p base regions b) : SafeBatch p base regions (a ++ b) := by
  intro peer mem
  rcases List.mem_append.mp mem with h | h
  · exact first peer h
  · exact last peer h

theorem SafeBatch.forCompare {ps : List Peer} {inner : List Region}
    (safe : SafeBatch p base regions ps) (cover : Covers regions inner) :
    ByteComparison.RISCV64.SafeBatch p (compareAt base) inner ps := by
  intro peer mem
  have h := (safe peer mem).nested
  refine ⟨h.ordinary, h.wrapperCode, h.leafCode, ?_⟩
  intro r hr x inside
  obtain ⟨q,hq,inQ⟩ := cover r hr x inside
  exact h.data q hq x inQ

#print axioms Path.observed

end Libp2p.PeerFind.RISCV64
