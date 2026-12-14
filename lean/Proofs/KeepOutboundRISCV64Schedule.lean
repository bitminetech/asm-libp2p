import Proofs.KeepOutboundRISCV64Return
import Proofs.KeepOutboundRISCV64Branch
import Proofs.ListOutboundRISCV64Interleavings

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement

open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


theorem Prefix.run {events : List Observation} (path : Prefix c p t events u)
    (pc : u.regs.get? .PC = some c.stop) : Run c t events u := by
  induction path with
  | nil => exact .done _ pc
  | next step _ ih => exact .next (step [] (by simp)) (ih pc)

theorem Prefix.schedule {events : List Observation} (path : Prefix c p t events u)
    (pc : u.regs.get? .PC = some c.stop)
    (past : List (Address × BitVec 8)) (groups : List (List (Address × BitVec 8)))
    (length : groups.length = events.length + 1)
    (before : ∀ w ∈ past, PeerSafe c p w.1)
    (safe : ∀ w ∈ groups.flatten, PeerSafe c p w.1) :
    Interleaves c p (applyPeerWrites t past) events groups (applyPeerWrites u (past ++ groups.flatten)) := by
  induction path generalizing past groups with
  | nil =>
    cases groups with
    | nil => contradiction
    | cons head rest =>
      have empty : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using length)
      subst rest
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,ListOutbound.RISCV64.applyPeerWrites_append]
      exact .done _ _ (by rw [applyPeerWrites_regs];exact pc)
  | next step _ ih =>
    cases groups with
    | nil => simp at length
    | cons head rest =>
      have valid : ∀ w ∈ past ++ head, PeerSafe c p w.1 := by
        intro w hw
        rcases List.mem_append.mp hw with h|h
        · exact before w h
        · exact safe w (by simp [h])
      have edge := step (past ++ head) valid
      rw [ListOutbound.RISCV64.applyPeerWrites_append] at edge
      have remaining := ih pc (past ++ head) rest (by simpa using length) valid
        (fun w h => safe w (by simp [h]))
      simp only [List.flatten_cons,← List.append_assoc]
      exact .next edge remaining

end Libp2p.KeepOutbound.RISCV64
