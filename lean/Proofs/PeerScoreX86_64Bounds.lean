import Proofs.PeerScoreX86_64Restore

namespace Libp2p.IpCount.X86_64

theorem referenceBound (base state : X86.Val) (key : Key) (cursor : Nat) (rows : List Entry) :
    (scanTrace base state key cursor rows).length ≤ 18*rows.length + 2 := by
  induction rows generalizing cursor with
  | nil => simp [scanTrace]
  | cons row rows ih =>
    have head : (segmentSites key row).length ≤ 18 := by
      unfold segmentSites
      repeat' split
      all_goals decide
    have tail := ih (cursor+stride)
    simp only [scanTrace,List.length_append,List.length_map,List.length_cons]
    omega

end Libp2p.IpCount.X86_64

namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private theorem lengthChoice {α : Type} (b : Prop) [Decidable b] (l r : List α) :
    (if b then l else r).length = if b then l.length else r.length := by split <;> rfl

private theorem parameterLength (c : Call) (i : Nat) : (parametersEvents c i).length = 14 := rfl
private theorem pairLength (c : Call) : (pairEvents c).length = 8 := rfl
private theorem indexLength (c : Call) : (indexEvents c).length = 9 := rfl

private theorem timeLength (c : Call) (i : Nat) (x : Word) :
    (minTimeEvents c i x).length ≤ 6 := by
  unfold minTimeEvents
  split <;> simp [opTimeReadEvents,opTimeEqEvents,opTimeLtEvents,opTimeGtEvents,opTimeUnordEvents]

private theorem capLength (c : Call) (x : Word) :
    (minCapEvents c x).length ≤ 6 := by
  unfold minCapEvents
  split <;> simp [opCapReadEvents,opCapEqEvents,opCapLtEvents,opCapGtEvents,opCapUnordEvents]

private theorem bodyBound (c : Call) (i : Nat) : (bodyEvents c i).length ≤ 252 := by
  have time := timeLength c i (Binary64.convert (quanta c.a.q (c.a.q.topic i)))
  simp only [bodyEvents,lookupEvents,prepareParamEvents,paramTempEvents,paramTemp2Events,
    jumpParamEvents,readParamEvents,getCellEvents,saveParamEvents,preparePairEvents,
    pairTopicEvents,pairTempEvents,jumpPairEvents,readPairEvents,loadCellsEvents,
    activeValueEvents,meshEvents,joinedEvents,doTimeEvents,quantumEvents,
    scaleEvents,fallbackEvents,divideEvents,unsignedEvents,testSignEvents,
    opLowFloatEvents,halfEvents,opHalfFloatEvents,opDoubleEvents,opTimeMulEvents,
    opTimeAddEvents,adjustEvents,activationEvents,deficitEvents,doDeficitEvents,
    opDeficitSubEvents,opDeficitSquareEvents,opDeficitMulEvents,opDeficitAddEvents,doFirstEvents,
    opFirstMulEvents,opFirstAddEvents,doFailureEvents,opFailureMulEvents,opFailureAddEvents,
    doInvalidEvents,opInvalidSquareEvents,opInvalidMulEvents,opInvalidAddEvents,doSumEvents,
    opSumMulEvents,opSumAddEvents,storeTotalEvents,List.length_append,List.length_map,
    lengthChoice,List.length_cons,List.length_nil,parameterLength,pairLength]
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
  have scan := IpCount.X86_64.referenceBound c.count c.a.state c.a.q.address c.a.peers c.a.q.entries
  have cap := capLength c (topics .x86_64 c.a.q 0 0 c.a.q.topicCount)
  simp only [events,computeEvents,enterEvents,push0Events,push1Events,
    push2Events,push3Events,push4Events,push5Events,beginFrameEvents,
    saveNowEvents,initTotalEvents,enabledEvents,disabledEvents,startEvents,
    prepareIndexEvents,jumpIndexEvents,readIndexEvents,appEvents,testCapEvents,
    doAppEvents,opAppMulEvents,opAppAddEvents,colocationEvents,saveTotalEvents,
    jumpIpEvents,excessEvents,compareCountEvents,differenceEvents,opCountFloatEvents,
    doExcessEvents,opExcessSquareEvents,opExcessMulEvents,opExcessAddEvents,penaltyEvents,
    testPenaltyEvents,doPenaltyEvents,opPenaltySubEvents,opPenaltySquareEvents,opPenaltyMulEvents,
    opPenaltyAddEvents,finishEvents,publishEvents,restoreEvents,List.length_append,
    List.length_map,lengthChoice,List.length_cons,List.length_nil,indexLength,
    ipEvents,IpCount.X86_64.publicTrace,IpCount.X86_64.setupTrace,IpCount.X86_64.exitTrace,instructionBound]
  repeat' first | omega | split

end Libp2p.PeerScore.X86_64
