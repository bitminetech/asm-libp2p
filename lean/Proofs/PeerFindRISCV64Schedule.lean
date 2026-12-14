import Proofs.PeerFindRISCV64Path

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_append)

variable {p : Placement} {base : Address} {regions : List Region}
  {s t : Machine} {events : List Event}

theorem Path.schedule (path : Path p base regions events s t)
    (earlier : List Peer) (groups : List (List Peer))
    (size : groups.length = events.length + 1)
    (priorSafe : SafeBatch p base regions earlier)
    (safe : SafeBatch p base regions groups.flatten) :
    Scheduled p base groups events (applyPeers s earlier)
      (applyPeers t (earlier ++ groups.flatten)) := by
  induction path generalizing earlier groups with
  | done =>
    cases groups with
    | nil => simp at size
    | cons group remaining =>
      have empty : remaining = [] := List.length_eq_zero_iff.mp (by simpa using size)
      subst remaining
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, applyPeers_append]
      exact .done _ group
  | @step i tail before mid final step rest ih =>
    cases groups with
    | nil => simp at size
    | cons group remaining =>
      have nowSafe : SafeBatch p base regions group :=
        fun peer included => safe peer (List.mem_append_left _ included)
      have restSafe : SafeBatch p base regions remaining.flatten :=
        fun peer included => safe peer (List.mem_append_right _ included)
      have joined := priorSafe.append nowSafe
      have next := step.replay (earlier ++ group) joined
      have observed := observation_peers before base i (earlier ++ group)
      rw [applyPeers_append before] at next observed
      have nextSize : remaining.length = tail.length + 1 := by
        simp only [List.length_cons] at size
        omega
      have done := ih (earlier ++ group) remaining nextSize joined restSafe
      rw [List.append_assoc] at done
      exact .step next observed done
  | @comparator job left right out sp inputs inner tail before mid final cover cmp rest ih =>
    let prefixGroups := groups.take inner.length
    let suffixGroups := groups.drop inner.length
    have splitGroups : prefixGroups ++ suffixGroups = groups := List.take_append_drop _ _
    rw [List.length_append] at size
    have small : inner.length ≤ groups.length := by omega
    have n : (prefixGroups ++ [[]]).length = inner.length + 1 := by
      rw [List.length_append, List.length_take, Nat.min_eq_left small]
      rfl
    have k : suffixGroups.length = tail.length + 1 := by
      rw [List.length_drop]
      omega
    have splitWrites : groups.flatten = prefixGroups.flatten ++ suffixGroups.flatten := by
      rw [← splitGroups, List.flatten_append]
    rw [splitWrites] at safe
    have first : SafeBatch p base regions prefixGroups.flatten :=
      fun w h => safe w (List.mem_append_left _ h)
    have last : SafeBatch p base regions suffixGroups.flatten :=
      fun w h => safe w (List.mem_append_right _ h)
    have h := cmp.schedule earlier (prefixGroups ++ [[]]) n (priorSafe.forCompare cover)
      (by simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.nil_append, List.append_nil] using first.forCompare cover)
    rw [List.flatten_append,List.flatten_cons,List.flatten_nil,List.nil_append,List.append_nil] at h
    have done := ih (earlier ++ prefixGroups.flatten) suffixGroups k (priorSafe.append first) last
    have result := Scheduled.comparator h done
    rw [splitGroups, List.append_assoc, ← splitWrites] at result
    exact result

theorem Path.scheduled (path : Path p base regions events s t)
    (groups : List (List Peer)) (size : groups.length = events.length + 1)
    (safe : SafeBatch p base regions groups.flatten) :
    Scheduled p base groups events s (applyPeers t groups.flatten) := by
  simpa only [Copy.RISCV64.applyPeers_nil,List.nil_append] using
    path.schedule [] groups size (by simp [SafeBatch]) safe

#print axioms Path.scheduled

end Libp2p.PeerFind.RISCV64
