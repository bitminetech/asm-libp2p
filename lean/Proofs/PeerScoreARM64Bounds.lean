import Proofs.PeerScoreARM64Restore

namespace Libp2p.IpCount.ARM64

theorem referenceBound (base state : Word) (key : Key) (cursor : Nat) (rows : List Entry) :
    (referenceTrace base state key cursor rows).length ≤ 18*rows.length + 1 := by
  induction rows generalizing cursor with
  | nil => simp [referenceTrace]
  | cons row rows ih =>
    have head : (segmentSites key row).length ≤ 18 := by
      unfold segmentSites
      repeat' split
      all_goals decide
    have tail := ih (cursor+stride)
    simp only [referenceTrace,List.length_append,List.length_map,List.length_cons]
    omega

end Libp2p.IpCount.ARM64

namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


private theorem lengthChoice {α : Type} (b : Prop) [Decidable b] (l r : List α) :
    (if b then l else r).length = if b then l.length else r.length := by split <;> rfl

private theorem parameterLength (c : Call) (i : Nat) : (parametersEvents c i).length = 18 := rfl
private theorem pairLength (c : Call) : (pairEvents c).length = 9 := rfl
private theorem indexLength (c : Call) : (indexEvents c).length = 11 := rfl

private theorem bodyBound (c : Call) (i : Nat) : (bodyEvents c i).length ≤ 252 := by
  simp only [bodyEvents, lookupEvents, prepareParamEvents, jumpParamEvents, readParamEvents, paramCheckEvents,
    getCellEvents, preparePairEvents, pairTopicEvents, pairTempEvents, jumpPairEvents, readPairEvents,
    activeEvents, meshEvents, testMeshEvents, joinedBranchEvents, doQuantumEvents, doTimeEvents,
    activeBranchEvents, deficitBranchEvents, doDeficitEvents, doFirstEvents, doFailureEvents, doInvalidEvents,
    doSumEvents, List.length_append,List.length_map,parameterLength,pairLength,lengthChoice,List.length_cons,
    List.length_nil]
  repeat' first | omega | split

private theorem loopBound (c : Call) (i n : Nat) : (loopEvents c i n).length ≤ 2+256*n := by
  induction n generalizing i with
  | zero => simp [loopEvents,loopCheckEvents]
  | succ n ih =>
    have step := bodyBound c i
    have tail := ih (i+1)
    simp only [loopEvents,List.length_append,List.length_map,loopCheckEvents,advanceEvents,
      List.length_cons,List.length_nil]
    omega

theorem bounded (c : Call) : (events c).length ≤ instructionBound c.a.q := by
  have loop := loopBound c 0 c.a.q.topicCount
  have scan := IpCount.ARM64.referenceBound c.count c.a.state c.a.q.address c.a.peers c.a.q.entries
  simp only [events,computeEvents,leadEvents,save0Events,save2Events,save3Events,save4Events,save5Events,
    save6Events,initializeEvents,enabledBranchEvents,startEvents,prepareIndexEvents,jumpIndexEvents,
    readIndexEvents,appEvents,capBranchEvents,applyCapEvents,doAppEvents,colocationEvents,saveTotalEvents,
    jumpIpEvents,restoreTotalEvents,ipEvents,IpCount.ARM64.publicObservations,IpCount.ARM64.setupObservations,
    IpCount.ARM64.returnObservations,excessEvents,excessBranchEvents,doExcessEvents,penaltyEvents,
    penaltyBranchEvents,doPenaltyEvents,publishEvents,restoreEvents,List.length_append,List.length_map,
    indexLength,lengthChoice,List.length_cons,List.length_nil,instructionBound]
  repeat' first | omega | split

end Libp2p.PeerScore.ARM64
