import Proofs.PeerScoreARM64ScanSafe
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


private theorem indexSafe (e : Boundary c s)  :
    AllIn (Event.allowed c) (indexEvents c) := by
  rw [indexEvents,allMap,allMap]
  intro j hj
  have bound : j < 11 := by
    simp [PeerIdx.ARM64.path] at hj
    omega
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stackRead c 112 (by decide) (by decide)
  · exact Or.inr (e.geometry.headerRead (k:=1328) (by decide))
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact stackRead c 120 (by decide) (by decide)
  · exact True.intro
  · exact True.intro

private theorem parametersSafe (e : Boundary c s) {i : Nat} (hi : i < c.a.q.topicCount) :
    AllIn (Event.allowed c) (parametersEvents c i) := by
  rw [parametersEvents,allMap,allMap]
  intro j hj
  have bound : j < 18 := List.mem_range.mp hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stackRead c 128 (by decide) (by decide)
  · exact Or.inr (e.geometry.headerRead (k:=1344) (by decide))
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · change Readable c (c.a.topic i) 8
    apply Or.inr;simpa [word] using e.geometry.topicRead (k:=0) hi (by decide)
  · exact True.intro
  · exact True.intro
  · exact Or.inr (e.geometry.topicRead (k:=8) hi (by decide))
  · exact True.intro
  · exact True.intro
  · exact Or.inr (e.geometry.headerRead (k:=920) (by decide))
  · exact True.intro
  · exact True.intro
  · exact stackRead c 136 (by decide) (by decide)
  · exact True.intro
  · exact True.intro

private theorem pairSafe (e : Boundary c s)  :
    AllIn (Event.allowed c) (pairEvents c) := by
  rw [pairEvents,allMap,allMap]
  intro j hj
  have bound : j < 9 := by
    simp [PeerTopicAt.ARM64.path] at hj
    omega
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (e.geometry.headerRead (k:=1352) (by decide))
  · exact stackRead c 128 (by decide) (by decide)
  · change Readable c (c.frame+128+8) 8
    rw [BitVec.add_assoc];exact stackRead c 136 (by decide) (by decide)
  · exact True.intro
  · exact Or.inr (e.geometry.headerRead (k:=1360) (by decide))
  · exact True.intro
  · exact stackRead c 144 (by decide) (by decide)
  · exact True.intro
  · exact True.intro

private theorem mapIf {α β : Type} (f : α → β) {b : Prop} [Decidable b] (x y : List α) :
    List.map f (if b then x else y) = if b then List.map f x else List.map f y := by split <;> rfl

theorem bodySafe (e : Boundary c s) {i : Nat} (hi : i < c.a.q.topicCount) :
    AllIn (Event.allowed c) (bodyEvents c i) := by
  have f136 : Readable c (c.frame+136) 8 := stackRead c 136 (by decide) (by decide)
  have f144 : Readable c (c.frame+144) 8 := stackRead c 144 (by decide) (by decide)
  have f152 : Readable c (c.frame+152) 8 := stackRead c 152 (by decide) (by decide)
  have w128 : c.writable (c.frame+128) := stackWrite c 128 (by decide) (by decide)
  have w136 : c.writable (c.frame+136) := stackWrite c 136 (by decide) (by decide)
  have w152 : c.writable (c.frame+152) := stackWrite c 152 (by decide) (by decide)
  have x0 : Readable c (c.a.cell i+0) 8 := .inr (e.geometry.cellRead (k:=0) hi (by decide))
  have x8 : Readable c (c.a.cell i+8) 8 := .inr (e.geometry.cellRead (k:=8) hi (by decide))
  have x24 : Readable c (c.a.cell i+24) 8 := .inr (e.geometry.cellRead (k:=24) hi (by decide))
  have x32 : Readable c (c.a.cell i+32) 8 := .inr (e.geometry.cellRead (k:=32) hi (by decide))
  have x40 : Readable c (c.a.cell i+40) 8 := .inr (e.geometry.cellRead (k:=40) hi (by decide))
  have x48 : Readable c (c.a.cell i+48) 8 := .inr (e.geometry.cellRead (k:=48) hi (by decide))
  have p0 : Readable c (c.a.params i+0) 8 := .inr (e.geometry.paramsRead (k:=0) hi (by decide))
  have p8 : Readable c (c.a.params i+8) 8 := .inr (e.geometry.paramsRead (k:=8) hi (by decide))
  have p16 : Readable c (c.a.params i+16) 8 := .inr (e.geometry.paramsRead (k:=16) hi (by decide))
  have p24 : Readable c (c.a.params i+24) 8 := .inr (e.geometry.paramsRead (k:=24) hi (by decide))
  have p32 : Readable c (c.a.params i+32) 8 := .inr (e.geometry.paramsRead (k:=32) hi (by decide))
  have p56 : Readable c (c.a.params i+56) 8 := .inr (e.geometry.paramsRead (k:=56) hi (by decide))
  have p72 : Readable c (c.a.params i+72) 8 := .inr (e.geometry.paramsRead (k:=72) hi (by decide))
  have p88 : Readable c (c.a.params i+88) 8 := .inr (e.geometry.paramsRead (k:=88) hi (by decide))
  have p104 : Readable c (c.a.params i+104) 8 := .inr (e.geometry.paramsRead (k:=104) hi (by decide))
  have p120 : Readable c (c.a.params i+120) 8 := .inr (e.geometry.paramsRead (k:=120) hi (by decide))
  simp only [bodyEvents, lookupEvents, prepareParamEvents, jumpParamEvents, readParamEvents, paramCheckEvents,
    getCellEvents, preparePairEvents, pairTopicEvents, pairTempEvents, jumpPairEvents, readPairEvents,
    activeEvents, meshEvents, testMeshEvents, joinedBranchEvents, doQuantumEvents, doTimeEvents,
    activeBranchEvents, deficitBranchEvents, doDeficitEvents, doFirstEvents, doFailureEvents, doInvalidEvents,
    doSumEvents, parametersSafe e hi,pairSafe e,List.map_append,List.map_cons,List.map_nil,mapIf,allCons,allEmpty,allChoice,
    Event.allowed,Allowed,allBoth,true_and,and_true,ite_self,
    f136,f144,f152,w128,w136,w152,x0,x8,x24,x32,x40,x48,p0,p8,p16,p24,p32,p56,p72,p88,p104,p120]

theorem loopSafe (e : Boundary c s) (i n : Nat) (size : i+n ≤ c.a.q.topicCount) :
    AllIn (Event.allowed c) (loopEvents c i n) := by
  induction n generalizing i with
  | zero => simp only [loopEvents,loopCheckEvents,List.map_append,List.map_cons,List.map_nil,mapIf,allCons,allEmpty,allChoice,
    Event.allowed,Allowed,allBoth,true_and,and_true,ite_self]
  | succ n ih =>
    have step := bodySafe e (i:=i) (by omega)
    have tail := ih (i+1) (by omega)
    simp only [loopEvents,loopCheckEvents,advanceEvents,step,tail,List.map_append,List.map_cons,List.map_nil,mapIf,allCons,allEmpty,allChoice,
    Event.allowed,Allowed,allBoth,true_and,and_true,ite_self]

theorem safe (e : Boundary c s) : Safe c (events c) := by
  have loop := loopSafe e 0 c.a.q.topicCount (by omega)
  have clock : Readable c (c.a.now+0) 8 := .inr (.inr ⟨BitVec.add_zero _,rfl⟩)
  have out : c.writable (c.a.output+0) := .inr (BitVec.add_zero _)
  have f0 : Readable c (c.frame+0) 8 := stackRead c 0 (by decide) (by decide)
  have f8 : Readable c (c.frame+8) 8 := stackRead c 8 (by decide) (by decide)
  have f16 : Readable c (c.frame+16) 8 := stackRead c 16 (by decide) (by decide)
  have f24 : Readable c (c.frame+24) 8 := stackRead c 24 (by decide) (by decide)
  have f32 : Readable c (c.frame+32) 8 := stackRead c 32 (by decide) (by decide)
  have f40 : Readable c (c.frame+40) 8 := stackRead c 40 (by decide) (by decide)
  have f48 : Readable c (c.frame+48) 8 := stackRead c 48 (by decide) (by decide)
  have f56 : Readable c (c.frame+56) 8 := stackRead c 56 (by decide) (by decide)
  have f64 : Readable c (c.frame+64) 8 := stackRead c 64 (by decide) (by decide)
  have f72 : Readable c (c.frame+72) 8 := stackRead c 72 (by decide) (by decide)
  have f80 : Readable c (c.frame+80) 8 := stackRead c 80 (by decide) (by decide)
  have f88 : Readable c (c.frame+88) 8 := stackRead c 88 (by decide) (by decide)
  have f96 : Readable c (c.frame+96) 8 := stackRead c 96 (by decide) (by decide)
  have f104 : Readable c (c.frame+104) 8 := stackRead c 104 (by decide) (by decide)
  have f120 : Readable c (c.frame+120) 8 := stackRead c 120 (by decide) (by decide)
  have w0 : c.writable (c.frame+0) := stackWrite c 0 (by decide) (by decide)
  have w8 : c.writable (c.frame+8) := stackWrite c 8 (by decide) (by decide)
  have w16 : c.writable (c.frame+16) := stackWrite c 16 (by decide) (by decide)
  have w24 : c.writable (c.frame+24) := stackWrite c 24 (by decide) (by decide)
  have w32 : c.writable (c.frame+32) := stackWrite c 32 (by decide) (by decide)
  have w40 : c.writable (c.frame+40) := stackWrite c 40 (by decide) (by decide)
  have w48 : c.writable (c.frame+48) := stackWrite c 48 (by decide) (by decide)
  have w56 : c.writable (c.frame+56) := stackWrite c 56 (by decide) (by decide)
  have w64 : c.writable (c.frame+64) := stackWrite c 64 (by decide) (by decide)
  have w72 : c.writable (c.frame+72) := stackWrite c 72 (by decide) (by decide)
  have w80 : c.writable (c.frame+80) := stackWrite c 80 (by decide) (by decide)
  have w88 : c.writable (c.frame+88) := stackWrite c 88 (by decide) (by decide)
  have w96 : c.writable (c.frame+96) := stackWrite c 96 (by decide) (by decide)
  have w112 : c.writable (c.frame+112) := stackWrite c 112 (by decide) (by decide)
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
  simp only [Safe,events,computeEvents,leadEvents,save0Events,save2Events,save3Events,save4Events,save5Events,
    save6Events,initializeEvents,enabledBranchEvents,startEvents,prepareIndexEvents,jumpIndexEvents,
    readIndexEvents,appEvents,capBranchEvents,applyCapEvents,doAppEvents,colocationEvents,saveTotalEvents,
    jumpIpEvents,restoreTotalEvents,ipSafe e,indexSafe e,loop,clock,out,excessEvents,excessBranchEvents,
    doExcessEvents,penaltyEvents,penaltyBranchEvents,doPenaltyEvents,publishEvents,restoreEvents,
    List.map_append,List.map_cons,List.map_nil,mapIf,allCons,allEmpty,allChoice,
    Event.allowed,Allowed,allBoth,true_and,and_true,ite_self,
    f0,f8,f16,f24,f32,f40,f48,f56,f64,f72,f80,f88,f96,f104,f120,w0,w8,w16,w24,w32,w40,w48,w56,w64,w72,w80,w88,w96,w112,s920,s992,s1000,s1008,s1016,s1024,s1040,s1352,r120,r128]

end Libp2p.PeerScore.ARM64
