import Proofs.PromiseDropPeerRISCV64Control
import Requirements.PromiseDropPeerRISCV64Equal
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine}

theorem appendWrites (s : Machine) (a b : List Peer) :
    applyPeerWrites s (a ++ b) = applyPeerWrites (applyPeerWrites s a) b := by
  simp [applyPeerWrites, List.foldl_append]


theorem ClosedRun.serial {c : Call} {p : Placement} {a b : Machine} {events : List Observation}
    (run : ClosedRun c p events a b) : Retires c.base events a b := by
  induction run with
  | done s => exact .done s
  | next edge _ ih => exact .next (edge [] (by simp)) ih

theorem ClosedRun.peers {c : Call} {p : Placement} {a b : Machine} {events : List Observation}
    (run : ClosedRun c p events a b) (writes : List Peer)
    (allowed : ∀ w ∈ writes, PeerSafe c p w.1) :
    ClosedRun c p events (applyPeerWrites a writes) (applyPeerWrites b writes) := by
  induction run with
  | done s => exact .done _
  | next edge _ ih =>
    refine .next (fun later permits => ?_) ih
    have combined : ∀ w ∈ writes ++ later, PeerSafe c p w.1 := by
      intro w member
      exact (List.mem_append.mp member).elim (allowed w) (permits w)
    simpa only [appendWrites] using edge (writes ++ later) combined

theorem ClosedRun.schedule {c : Call} {p : Placement} {a b : Machine} {events : List Observation}
    (run : ClosedRun c p events a b) (slots : List (List Peer))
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


end Libp2p.PromiseDropPeer.RISCV64
