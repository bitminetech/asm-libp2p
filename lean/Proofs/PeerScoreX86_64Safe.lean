import Proofs.PeerScoreX86_64LeafSafe
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 28000000

private theorem mapIf {α β : Type} (f : α → β) {b : Prop} [Decidable b] (x y : List α) :
    List.map f (if b then x else y) = if b then List.map f x else List.map f y := by split <;> rfl

private theorem minTimeSafe (e : Boundary rights c s) {i : Nat} (hi : i < c.a.q.topicCount) (x : Word) :
    AllIn (Event.allowed c) ((minTimeEvents c i x).map Event.localStep) := by
  have ok : Readable c (c.a.params i+24) 8 := .inr (e.geometry.paramsRead (k:=24) hi (by decide))
  unfold minTimeEvents
  split <;> simp only [opTimeReadEvents,opTimeEqEvents,opTimeLtEvents,opTimeGtEvents,opTimeUnordEvents,
    List.map_append,List.map_cons,List.map_nil,mapIf,allCons,
    allEmpty,allChoice,Event.allowed,Allowed,allBoth,
    true_and,and_true,ite_self,ok]

private theorem minCapSafe (e : Boundary rights c s) (x : Word) :
    AllIn (Event.allowed c) ((minCapEvents c x).map Event.localStep) := by
  have ok : Readable c (c.a.state+1040) 8 := .inr (e.geometry.headerRead (k:=1040) (by decide))
  unfold minCapEvents
  split <;> simp only [opCapReadEvents,opCapEqEvents,opCapLtEvents,opCapGtEvents,opCapUnordEvents,
    List.map_append,List.map_cons,List.map_nil,mapIf,allCons,
    allEmpty,allChoice,Event.allowed,Allowed,allBoth,
    true_and,and_true,ite_self,ok]

theorem bodySafe (e : Boundary rights c s) {i : Nat} (hi : i < c.a.q.topicCount) :
    AllIn (Event.allowed c) (bodyEvents c i) := by
  have f0 : Readable c (c.frame) 8 := by simpa [word] using stackRead c 0 (by decide) (by decide)
  have f8 : Readable c (c.frame+8) 8 := stackRead c 8 (by decide) (by decide)
  have f16 : Readable c (c.frame+16) 8 := stackRead c 16 (by decide) (by decide)
  have f32 : Readable c (c.frame+32) 8 := stackRead c 32 (by decide) (by decide)
  have f64 : Readable c (c.frame+64) 8 := stackRead c 64 (by decide) (by decide)
  have f72 : Readable c (c.frame+72) 8 := stackRead c 72 (by decide) (by decide)
  have f80 : Readable c (c.frame+80) 8 := stackRead c 80 (by decide) (by decide)
  have f88 : Readable c (c.frame+88) 8 := stackRead c 88 (by decide) (by decide)
  have w8 : Writable c (c.frame+8) 8 := stackWrite c 8 (by decide) (by decide)
  have w16 : Writable c (c.frame+16) 8 := stackWrite c 16 (by decide) (by decide)
  have w32 : Writable c (c.frame+32) 8 := stackWrite c 32 (by decide) (by decide)
  have w64 : Writable c (c.frame+64) 8 := stackWrite c 64 (by decide) (by decide)
  have w72 : Writable c (c.frame+72) 8 := stackWrite c 72 (by decide) (by decide)
  have w80 : Writable c (c.frame+80) 8 := stackWrite c 80 (by decide) (by decide)
  have w88 : Writable c (c.frame+88) 8 := stackWrite c 88 (by decide) (by decide)
  have x0 : Readable c (c.a.cell i ) 8 := by
    apply Or.inr;simpa [word] using (e.geometry.cellRead (k:=0) hi (by decide))
  have x8 : Readable c (c.a.cell i+8) 8 := .inr (e.geometry.cellRead (k:=8) hi (by decide))
  have x24 : Readable c (c.a.cell i+24) 8 := .inr (e.geometry.cellRead (k:=24) hi (by decide))
  have x32 : Readable c (c.a.cell i+32) 8 := .inr (e.geometry.cellRead (k:=32) hi (by decide))
  have x40 : Readable c (c.a.cell i+40) 8 := .inr (e.geometry.cellRead (k:=40) hi (by decide))
  have x48 : Readable c (c.a.cell i+48) 8 := .inr (e.geometry.cellRead (k:=48) hi (by decide))
  have p0 : Readable c (c.a.params i ) 8 := by
    apply Or.inr;simpa [word] using (e.geometry.paramsRead (k:=0) hi (by decide))
  have p8 : Readable c (c.a.params i+8) 8 := .inr (e.geometry.paramsRead (k:=8) hi (by decide))
  have p16 : Readable c (c.a.params i+16) 8 := .inr (e.geometry.paramsRead (k:=16) hi (by decide))
  have p24 : Readable c (c.a.params i+24) 8 := .inr (e.geometry.paramsRead (k:=24) hi (by decide))
  have p32 : Readable c (c.a.params i+32) 8 := .inr (e.geometry.paramsRead (k:=32) hi (by decide))
  have p56 : Readable c (c.a.params i+56) 8 := .inr (e.geometry.paramsRead (k:=56) hi (by decide))
  have p72 : Readable c (c.a.params i+72) 8 := .inr (e.geometry.paramsRead (k:=72) hi (by decide))
  have p88 : Readable c (c.a.params i+88) 8 := .inr (e.geometry.paramsRead (k:=88) hi (by decide))
  have p104 : Readable c (c.a.params i+104) 8 := .inr (e.geometry.paramsRead (k:=104) hi (by decide))
  have p120 : Readable c (c.a.params i+120) 8 := .inr (e.geometry.paramsRead (k:=120) hi (by decide))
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
    opSumMulEvents,opSumAddEvents,storeTotalEvents,parametersSafe e hi,pairSafe e,
    minTimeSafe e hi,linkWrite c,f0,f8,f16,
    f32,f64,f72,f80,f88,
    w8,w16,w32,w64,w72,
    w80,w88,x0,x8,x24,
    x32,x40,x48,p0,p8,
    p16,p24,p32,p56,p72,
    p88,p104,p120,List.map_append,List.map_cons,
    List.map_nil,mapIf,allCons,allEmpty,allChoice,
    Event.allowed,Allowed,allBoth,true_and,and_true,
    ite_self]

theorem loopSafe (e : Boundary rights c s) (i n : Nat) (size : i+n ≤ c.a.q.topicCount) :
    AllIn (Event.allowed c) (loopEvents c i n) := by
  induction n generalizing i with
  | zero => simp only [loopEvents,loopCheckEvents,List.map_append,List.map_cons,List.map_nil,mapIf,allCons,allEmpty,allChoice,
    Event.allowed,Allowed,allBoth,true_and,and_true,ite_self]
  | succ n ih =>
    have step := bodySafe e (i:=i) (by omega)
    have tail := ih (i+1) (by omega)
    simp only [loopEvents,loopCheckEvents,advanceEvents,step,tail,List.map_append,List.map_cons,List.map_nil,mapIf,allCons,allEmpty,allChoice,
    Event.allowed,Allowed,allBoth,true_and,and_true,ite_self]

theorem safe (e : Boundary rights c s) : Safe c (events c) := by
  have loop := loopSafe e 0 c.a.q.topicCount (by omega)
  have clock : Readable c c.a.now 8 := .inr (.inr ⟨rfl,rfl⟩)
  have out : Writable c c.a.output 8 := ⟨rfl,.inl (.inr rfl)⟩
  have ret : Readable c c.stack 8 := .inl ⟨rfl,.inr (.inr rfl)⟩
  have f32 : Readable c (c.frame+32) 8 := stackRead c 32 (by decide) (by decide)
  have f40 : Readable c (c.frame+40) 8 := stackRead c 40 (by decide) (by decide)
  have f56 : Readable c (c.frame+56) 8 := stackRead c 56 (by decide) (by decide)
  have f104 : Readable c (c.frame+104) 8 := stackRead c 104 (by decide) (by decide)
  have f112 : Readable c (c.frame+112) 8 := stackRead c 112 (by decide) (by decide)
  have f120 : Readable c (c.frame+120) 8 := stackRead c 120 (by decide) (by decide)
  have f128 : Readable c (c.frame+128) 8 := stackRead c 128 (by decide) (by decide)
  have f136 : Readable c (c.frame+136) 8 := stackRead c 136 (by decide) (by decide)
  have f144 : Readable c (c.frame+144) 8 := stackRead c 144 (by decide) (by decide)
  have w0 : Writable c (c.frame) 8 := by simpa [word] using stackWrite c 0 (by decide) (by decide)
  have w32 : Writable c (c.frame+32) 8 := stackWrite c 32 (by decide) (by decide)
  have w48 : Writable c (c.frame+48) 8 := stackWrite c 48 (by decide) (by decide)
  have w104 : Writable c (c.frame+104) 8 := stackWrite c 104 (by decide) (by decide)
  have w112 : Writable c (c.frame+112) 8 := stackWrite c 112 (by decide) (by decide)
  have w120 : Writable c (c.frame+120) 8 := stackWrite c 120 (by decide) (by decide)
  have w128 : Writable c (c.frame+128) 8 := stackWrite c 128 (by decide) (by decide)
  have w136 : Writable c (c.frame+136) 8 := stackWrite c 136 (by decide) (by decide)
  have w144 : Writable c (c.frame+144) 8 := stackWrite c 144 (by decide) (by decide)
  have s920 : Readable c (c.a.state+920) 8 := .inr (e.geometry.headerRead (k:=920) (by decide))
  have s992 : Readable c (c.a.state+992) 8 := .inr (e.geometry.headerRead (k:=992) (by decide))
  have s1000 : Readable c (c.a.state+1000) 8 := .inr (e.geometry.headerRead (k:=1000) (by decide))
  have s1008 : Readable c (c.a.state+1008) 8 := .inr (e.geometry.headerRead (k:=1008) (by decide))
  have s1016 : Readable c (c.a.state+1016) 8 := .inr (e.geometry.headerRead (k:=1016) (by decide))
  have s1024 : Readable c (c.a.state+1024) 8 := .inr (e.geometry.headerRead (k:=1024) (by decide))
  have s1040 : Readable c (c.a.state+1040) 8 := .inr (e.geometry.headerRead (k:=1040) (by decide))
  have s1352 : Readable c (c.a.state+1352) 8 := .inr (e.geometry.headerRead (k:=1352) (by decide))
  have r120 : Readable c (c.a.peer+120) 8 := .inr (e.geometry.peerRead (k:=120) (by decide))
  have r128 : Readable c (c.a.peer+128) 8 := .inr (e.geometry.peerRead (k:=128) (by decide))
  simp only [events,computeEvents,enterEvents,push0Events,push1Events,
    push2Events,push3Events,push4Events,push5Events,beginFrameEvents,
    saveNowEvents,initTotalEvents,enabledEvents,disabledEvents,startEvents,
    prepareIndexEvents,jumpIndexEvents,readIndexEvents,appEvents,testCapEvents,
    doAppEvents,opAppMulEvents,opAppAddEvents,colocationEvents,saveTotalEvents,
    jumpIpEvents,excessEvents,compareCountEvents,differenceEvents,opCountFloatEvents,
    doExcessEvents,opExcessSquareEvents,opExcessMulEvents,opExcessAddEvents,penaltyEvents,
    testPenaltyEvents,doPenaltyEvents,opPenaltySubEvents,opPenaltySquareEvents,opPenaltyMulEvents,
    opPenaltyAddEvents,finishEvents,publishEvents,restoreEvents,clock,
    out,ret,ipSafe e,indexSafe e,loop,
    minCapSafe e,Safe,linkWrite c,f32,f40,
    f56,f104,f112,f120,f128,
    f136,f144,w0,w32,w48,
    w104,w112,w120,w128,w136,
    w144,s920,s992,s1000,s1008,
    s1016,s1024,s1040,s1352,r120,
    r128,List.map_append,List.map_cons,List.map_nil,mapIf,
    allCons,allEmpty,allChoice,Event.allowed,Allowed,
    allBoth,true_and,and_true,ite_self]


end Libp2p.PeerScore.X86_64
