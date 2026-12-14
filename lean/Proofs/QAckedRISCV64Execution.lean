import Proofs.QAckedRISCV64Return
import Proofs.QAckedRISCV64Branch
import Proofs.QAckedRISCV64Update

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


theorem serial (e : Entry c p s saved) :
    ∃ u, Prefix c p s (trace c) u ∧ Post c p s u saved := by
  obtain ⟨t,setup,h⟩ := invoke e
  obtain ⟨v,load,branch,reg⟩ := loadOffset e h
  have a23 := branchEdge e branch reg
  have next := branchReady branch
  by_cases miss : c.lookup.result = 0
  · rw [dest,if_pos miss] at next
    have mem : (after c v).mem = (referenceState c p s saved).mem := by
      simpa only [referenceState,changedWord,if_pos miss] using next.mem
    obtain ⟨u,tail,ok⟩ := finish e next.live next.stack mem
    refine ⟨u,setup.append ?_,ok⟩
    rw [finishPath,if_pos miss]
    exact .next load (.next a23 tail)
  · rw [dest,if_neg miss] at next
    obtain ⟨a,path,here,sp,mem⟩ := update e miss next (branch_keeps reg)
    obtain ⟨u,tail,ok⟩ := finish e here sp mem
    refine ⟨u,setup.append ?_,ok⟩
    rw [finishPath,if_neg miss]
    exact .next load (.next a23 (path.append tail))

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
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,QStreamOf.RISCV64.applyPeerWrites_append]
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
      rw [QStreamOf.RISCV64.applyPeerWrites_append] at edge
      have remaining := ih pc (past ++ head) rest (by simpa using length) valid
        (fun w h => safe w (by simp [h]))
      simp only [List.flatten_cons,← List.append_assoc]
      exact .next edge remaining

end Libp2p.QAcked.RISCV64
