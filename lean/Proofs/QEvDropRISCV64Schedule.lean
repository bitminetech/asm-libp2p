import Requirements.QEvDropRISCV64Equal
import Proofs.QEvDropRISCV64Finish

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

theorem appendWrites (s : Machine) (a b : List Peer) :
    applyPeerWrites s (a ++ b) = applyPeerWrites (applyPeerWrites s a) b := by
  simp [applyPeerWrites, List.foldl_append]


theorem ClosedRun.serial {c : Call} {p : Placement} {a b : Machine} {events : List Event}
    (run : ClosedRun c p a events b) : Retires c events a b := by
  induction run with
  | done s => exact .done
  | next edge _ ih => exact .next (edge [] (by simp)) ih

theorem ClosedRun.peers {c : Call} {p : Placement} {a b : Machine} {events : List Event}
    (run : ClosedRun c p a events b) (writes : List Peer)
    (allowed : ∀ w ∈ writes, PeerSafe c p w.1) :
    ClosedRun c p (applyPeerWrites a writes) events (applyPeerWrites b writes) := by
  induction run with
  | done s => exact .done _
  | next edge _ ih =>
    refine .next (fun later permits => ?_) ih
    have combined : ∀ w ∈ writes ++ later, PeerSafe c p w.1 := by
      intro w member
      exact (List.mem_append.mp member).elim (allowed w) (permits w)
    simpa only [appendWrites] using edge (writes ++ later) combined

theorem ClosedRun.schedule {c : Call} {p : Placement} {a b : Machine} {events : List Event}
    (run : ClosedRun c p a events b) (slots : List (List Peer))
    (size : slots.length = events.length + 1) (allowed : ∀ w ∈ slots.flatten, PeerSafe c p w.1) :
    Interleaves c a events slots (applyPeerWrites b slots.flatten) := by
  induction events generalizing a b slots with
  | nil =>
    cases run with
    | done s =>
      cases slots with
      | nil => simp at size
      | cons first rest =>
        have tailNil : rest = [] := by cases rest <;> simp_all
        subst rest
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at allowed ⊢
        exact .done _ first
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
        simp only [List.flatten_cons, appendWrites]
        exact .cpu (edge first firstAllowed) rest


end Libp2p.QEvDrop.RISCV64
