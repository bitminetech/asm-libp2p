import Proofs.QResetRISCV64Reserve

noncomputable section
namespace Libp2p.QReset.RISCV64

open Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_append)
variable [placement : Placement]

theorem Closed.peers {c : Call} {p : Mapping} {s t : Machine} {events : List Observation}
    (run : Closed c p events s t) (writes : List Peer) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Closed c p events (applyPeerWrites s writes) (applyPeerWrites t writes) := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    refine .next (fun extra allowed => ?_) ih
    have both : ∀ w ∈ writes ++ extra, PeerSafe c p w.1 := by
      intro w h
      exact (List.mem_append.mp h).elim (safe w) (allowed w)
    simpa only [applyPeerWrites_append] using edge (writes ++ extra) both

theorem Closed.schedule {c : Call} {p : Mapping} {s t : Machine} {events : List Observation}
    (run : Closed c p events s t) (slots : List (List Peer)) (length : slots.length = events.length + 1)
    (safe : ∀ w ∈ slots.flatten, PeerSafe c p w.1) :
    Interleaves c s events slots (applyPeerWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at length
    | cons first rest =>
      have empty : rest = [] := by cases rest <;> simp_all
      subst rest
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using Interleaves.done (c := c) s first
  | cons event tail ih =>
    cases run with
    | next edge rest =>
      cases slots with
      | nil => simp at length
      | cons first later =>
        have firstSafe : ∀ w ∈ first, PeerSafe c p w.1 := fun w present => safe w (by simp [present])
        have laterSafe : ∀ w ∈ later.flatten, PeerSafe c p w.1 := fun w present => safe w (by simp [present])
        have run := ih (rest.peers first firstSafe) later (by simpa using length) laterSafe
        rw [List.flatten_cons, applyPeerWrites_append]
        exact .cpu (edge first firstSafe) run

end Libp2p.QReset.RISCV64
