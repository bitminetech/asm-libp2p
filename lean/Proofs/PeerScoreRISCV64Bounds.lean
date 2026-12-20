import Proofs.PeerScoreRISCV64Complete

namespace Libp2p.IpCount.RISCV64
open Discv5.Baseline
private theorem traceBound (base state : Address) (key : Key) (cursor : Nat) (rows : List Entry) :
    (scanTrace base state key cursor rows).length ≤ 14 * rows.length + 1 := by
  induction rows generalizing cursor with
  | nil => simp [scanTrace]
  | cons row rows ih =>
    have tail := ih (cursor + stride)
    have checked (a : Address) (opened equal high family : Bool) :
        (checkedTrace base a opened equal high family).length ≤ 10 := by
      cases opened <;> cases equal <;> cases high <;> cases family <;> simp [checkedTrace]
    have head := checked (state + BitVec.ofNat 64 cursor)
      (decide (row.phase = 1#32)) (decide (row.peer.lo = key.lo))
      (decide (row.peer.hi = key.hi)) (decide (row.peer.family = key.family))
    simp only [scanTrace, List.length_append, retryTrace, List.length_cons, List.length_nil]
    omega

theorem publicBound (base state query output : Address) (key : Key) (table : Nat) (rows : List Entry) :
    (publicTrace base state query output key table rows).length ≤ 14 * rows.length + 11 := by
  have loop := traceBound base state key table rows
  simp only [publicTrace, List.length_append, setupTrace, exitTrace, List.length_cons, List.length_nil]
  omega

end Libp2p.IpCount.RISCV64

noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


private theorem lengthChoice (b : Prop) [Decidable b] (l r : List Observation) :
    (if b then l else r).length = if b then l.length else r.length := by split <;> rfl

private theorem paramLength (c : Call) (i : Nat) : (Params.RISCV64.trace (c.parametersCall i)).length = 20 := rfl
private theorem pairLength (c : Call) : (PeerTopicAt.RISCV64.trace c.pairCall).length = 11 := rfl
private theorem indexLength (c : Call) : (PeerIdx.RISCV64.trace c.indexCall).length = 13 := rfl

private theorem bodyBound (c : Call) (i : Nat) : (bodyEvents c i).length ≤ 253 := by
  simp only [bodyEvents, paramPath, paramArgsEvents, lookupEvents, pairPath, pairArgsEvents,
    pairReadEvents, activeEvents, testEvents, meshEvents, quantaEvents, timeEvents, timePath, min69Events,
    timeTermsEvents, meshBranchEvents, meshFieldsEvents, meshTermsEvents, contributionEvents,
    firstTermsEvents, failureTermsEvents, invalidTermsEvents, sumTopicEvents, List.length_append,
    List.length_map, paramLength, pairLength, lengthChoice, List.length_cons, List.length_nil]
  repeat' first | omega | split

private theorem loopBound (c : Call) (i n : Nat) : (loopEvents c i n).length ≤ 1 + 256*n := by
  induction n generalizing i with
  | zero => simp [loopEvents]
  | succ n ih =>
    have step := bodyBound c i
    have tail := ih (i+1)
    simp only [loopEvents, List.length_append, advanceEvents, List.length_cons, List.length_nil]
    omega

theorem bounded (c : Call) : (events c).length ≤ instructionBound c.a.q := by
  have loop := loopBound c 0 c.a.q.topicCount
  have rows := IpCount.RISCV64.publicBound c.count c.a.state (c.a.peer+96) (c.frame+120)
    c.a.q.address c.a.peers c.a.q.entries
  simp only [instructionBound, events, computeEvents, beginEvents, saveEvents, allTopicEvents,
    indexPath, indexArgsEvents, indexReadEvents, globalEvents, capEvents, min113Events,
    appTermsEvents, saveTotalEvents, ipPath, ipArgsEvents, countEvents, restoreTotalEvents,
    ipEvents, excessEvents, ipTermsEvents, penaltyBranchEvents, penaltyFieldsEvents, penaltyTermsEvents,
    storeEvents, restoreEvents, List.length_append, List.length_map, indexLength, lengthChoice,
    List.length_cons, List.length_nil]
  repeat' first | omega | split

end Libp2p.PeerScore.RISCV64
