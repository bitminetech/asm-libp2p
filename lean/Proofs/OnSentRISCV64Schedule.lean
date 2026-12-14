import Proofs.OnSentRISCV64Execution

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

open VarintLength.RISCV64 (applyPeerWrites_regs mappedBytes_peers)
open Slot.RISCV64 (Encoding)

theorem ClosedRun.serial {c : Call} {p : Mapping} {a b : Machine} {events : List Event}
    (run : ClosedRun c p events a b) : Retires c events a b := by
  induction run with
  | done s atCaller => exact .done s atCaller
  | next edge _ ih => exact .next (edge [] (by simp)) ih

theorem ClosedRun.peers {c : Call} {p : Mapping} {a b : Machine} {events : List Event}
    (run : ClosedRun c p events a b) (writes : List Peer)
    (allowed : ∀ w ∈ writes, PeerSafe c p w.1) :
    ClosedRun c p events (applyPeerWrites a writes) (applyPeerWrites b writes) := by
  induction run with
  | done s atCaller => exact .done _ (by simpa only [applyPeerWrites_regs] using atCaller)
  | next edge _ ih =>
    refine .next (fun later permits => ?_) ih
    have combined : ∀ w ∈ writes ++ later, PeerSafe c p w.1 := by
      intro w member
      exact (List.mem_append.mp member).elim (allowed w) (permits w)
    simpa only [Slot.RISCV64.applyPeerWrites_append] using edge (writes ++ later) combined

theorem ClosedRun.schedule {c : Call} {p : Mapping} {a b : Machine} {events : List Event}
    (run : ClosedRun c p events a b) (slots : List (List Peer))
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
    | next edge tail =>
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

private theorem encoding_eq {x y : Encoding} (same : Slot.RISCV64.Encoding.fetchResult x =
    Slot.RISCV64.Encoding.fetchResult y) : x = y := by
  cases x <;> cases y <;> simp_all [Slot.RISCV64.Encoding.fetchResult]

private theorem nested_unique {c : Conn.RISCV64.Call} {s t u : Machine} {event : Conn.RISCV64.Event}
    (first : Conn.RISCV64.Step c event s t) (second : Conn.RISCV64.Step c event s u) : t = u := by
  cases first with
  | wrapper _ fetched _ =>
    cases second with
    | wrapper _ fetched' _ =>
      exact (EStateM.Result.ok.inj (fetched.2.2.2.symm.trans fetched'.2.2.2)).2
  | leaf _ run =>
    cases second with
    | leaf _ run' =>
      obtain ⟨site, _, _, _, fetch, decode, retired, _⟩ := run.site
      obtain ⟨site', _, _, _, fetch', decode', retired', _⟩ := run'.site
      have same := encoding_eq (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
      rw [same] at decode retired
      have instr := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [instr] at retired
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2

private theorem fetched_unique {base : Address} {i j : Fin 24} {s t u : Machine}
    (first : fetchedStep base i s t) (second : fetchedStep base j s u) : t = u := by
  obtain ⟨_, fetch, decode, retired⟩ := first
  obtain ⟨_, fetch', decode', retired'⟩ := second
  have same : (siteAt i).encoding = (siteAt j).encoding :=
    encoding_eq (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
  rw [same] at decode retired
  have instr := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
  rw [instr] at retired
  exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2

private theorem Step.unique {c : Call} {s t u : Machine} {event : Event}
    (first : Step c event s t) (second : Step c event s u) : t = u := by
  cases first with
  | wrapper _ _ fetched =>
    generalize h : Event.wrapper _ = other at second
    cases second with
    | wrapper _ _ checked => exact fetched_unique fetched checked
    | lookup => contradiction
  | lookup checked _ =>
    cases second with
    | lookup checked' _ => exact nested_unique checked checked'

theorem Retires.unique {c : Call} {s t u : Machine} {events : List Event}
    (first : Retires c events s t) (second : Retires c events s u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | next edge _ ih =>
    cases second with
    | next edge' tail' =>
      cases edge.unique edge'
      exact ih tail'

end Libp2p.OnSent.RISCV64
