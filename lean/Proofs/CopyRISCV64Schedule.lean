import Proofs.CopyRISCV64LocalScalar

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def applyPeers (s : Machine) (peers : List Peer) : Machine := peers.foldl applyPeer s

def SafeBatch (p : Placement) (base : Address) (inputs : List Region) (output : Region)
    (peers : List Peer) : Prop := ∀ peer ∈ peers, PeerSafe p base inputs output peer.1

theorem applyPeers_append (s : Machine) (a b : List Peer) :
    applyPeers s (a ++ b) = applyPeers (applyPeers s a) b :=
  List.foldl_append

theorem applyPeers_regs (s : Machine) (peers : List Peer) :
    (applyPeers s peers).regs = s.regs := by
  induction peers generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyPeers (applyPeer s w) rest).regs = _
    rw [ih]
    rfl

theorem Context.peers {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (context : Context p base s t)
    (peers : List Peer) (safe : SafeBatch p base inputs output peers) :
    Context p base s (applyPeers t peers) := by
  induction peers generalizing t with
  | nil => exact context
  | cons w rest ih =>
    exact ih (context.peer w (safe w (by simp))) (fun p hp => safe p (by simp [hp]))

def ClosedStep (p : Placement) (base target : Address) (inputs : List Region) (output : Region)
    (i : Index) (event : Event) (s t : Machine) : Prop :=
  sitePC base i ≠ target ∧
    ∀ peers : List Peer, SafeBatch p base inputs output peers →
      Fetched base i (applyPeers s peers) (applyPeers t peers) ∧
      observation base i (applyPeers s peers) = event

inductive ClosedRun (p : Placement) (base target : Address) (inputs : List Region) (output : Region) :
    List Index → List Event → Machine → Machine → Prop where
  | stop {s : Machine} : s.regs.get? .PC = some target → ClosedRun p base target inputs output [] [] s s
  | step {i : Index} {indices : List Index} {event : Event} {events : List Event} {s t u : Machine} :
    ClosedStep p base target inputs output i event s t →
    ClosedRun p base target inputs output indices events t u →
    ClosedRun p base target inputs output (i :: indices) (event :: events) s u

inductive Scheduled (base target : Address) :
    List (List Peer) → List Index → List Event → Machine → Machine → Prop where
  | done {s : Machine} (group : List Peer) :
    (applyPeers s group).regs.get? .PC = some target →
    Scheduled base target [group] [] [] s (applyPeers s group)
  | step {i : Index} {indices : List Index} {event : Event} {events : List Event}
      {s t u : Machine} {group : List Peer} {groups : List (List Peer)} :
    sitePC base i ≠ target → Fetched base i (applyPeers s group) t →
    observation base i (applyPeers s group) = event →
    Scheduled base target groups indices events t u →
    Scheduled base target (group :: groups) (i :: indices) (event :: events) s u

theorem SafeBatch.append {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {a b : List Peer} (first : SafeBatch p base inputs output a) (second : SafeBatch p base inputs output b) :
    SafeBatch p base inputs output (a ++ b) := by
  intro peer mem
  rcases List.mem_append.mp mem with left | right
  · exact first peer left
  · exact second peer right

theorem ClosedRun.schedule {p : Placement} {base target : Address} {inputs : List Region}
    {output : Region} {indices : List Index} {events : List Event} {s t : Machine}
    (run : ClosedRun p base target inputs output indices events s t)
    (earlier : List Peer) (groups : List (List Peer))
    (size : groups.length = indices.length + 1)
    (earlierSafe : SafeBatch p base inputs output earlier)
    (safe : SafeBatch p base inputs output groups.flatten) :
    Scheduled base target groups indices events (applyPeers s earlier) (applyPeers t (earlier ++ groups.flatten)) := by
  induction run generalizing earlier groups with
  | stop pc =>
    cases groups with
    | nil => simp at size
    | cons group remain =>
      have zero : remain.length = 0 := by change remain.length + 1 = 1 at size; omega
      have empty := List.length_eq_zero_iff.mp zero
      subst remain
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, applyPeers_append]
      refine .done group ?_
      rw [applyPeers_regs, applyPeers_regs]
      exact pc
  | step localStep rest ih =>
    cases groups with
    | nil => simp at size
    | cons group groups =>
      simp only [List.length_cons] at size
      have groupSafe : SafeBatch p base inputs output group :=
        fun peer mem => safe peer (List.mem_append_left _ mem)
      have laterSafe : SafeBatch p base inputs output groups.flatten :=
        fun peer mem => safe peer (List.mem_append_right _ mem)
      have joined := earlierSafe.append groupSafe
      obtain ⟨step, obs⟩ := localStep.2 (earlier ++ group) joined
      rw [applyPeers_append] at step obs
      have tail := ih (earlier ++ group) groups (by omega) joined laterSafe
      simp only [List.flatten_cons, ← List.append_assoc]
      exact .step localStep.1 step obs tail

end Libp2p.Copy.RISCV64
