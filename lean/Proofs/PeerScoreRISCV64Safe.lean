import Proofs.PeerScoreRISCV64ScanSafe
import Proofs.PeerScoreRISCV64Bounds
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



private def Ok (c : Call) : Option (Word × Nat) → Prop
  | none => True
  | some (a,n) => Allowed c a n

private theorem okCons (o : Observation) (xs : List Observation) :
    Safe c (o :: xs) ↔ Ok c o.data ∧ Safe c xs := by
  have d : Ok c o.data ↔ ∀ a n, o.data = some (a,n) → Allowed c a n := by
    cases o.data with
    | none => simp [Ok]
    | some v => rcases v with ⟨x,y⟩; simp [Ok]
  simp only [d,Safe,List.forall_mem_cons]

private theorem empty : Safe c [] := by simp [Safe]

private theorem both (x y : List Observation) : Safe c (x ++ y) ↔ Safe c x ∧ Safe c y := by
  simp only [Safe,List.forall_mem_append]

private theorem choice (b : Prop) [Decidable b] (x y : List Observation) :
    Safe c (if b then x else y) ↔ if b then Safe c x else Safe c y := by split <;> rfl

private theorem dataAt (b i d) : (event b i d).data = d := rfl

private theorem indexSafe (e : Boundary c p s) :
    Safe c ((PeerIdx.RISCV64.trace c.indexCall).map indexObservation) := by
  simp only [PeerIdx.RISCV64.trace,PeerIdx.RISCV64.path,List.map_cons,List.map_nil,okCons,empty]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · exact Or.inl (Or.inl ⟨rfl,c.localAt 128 (by decide) (by decide)⟩)
  · exact Or.inl (Or.inr (e.geometry.headerRead (k:=1328) (by decide)))
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact Or.inl (Or.inl ⟨rfl,c.localAt 136 (by decide) (by decide)⟩)
  · exact True.intro
  · exact True.intro

private theorem parametersSafe (e : Boundary c p s) {i : Nat} (hi : i < c.a.q.topicCount) :
    Safe c ((Params.RISCV64.trace (c.parametersCall i)).map parametersObservation) := by
  simp only [Params.RISCV64.trace,Params.RISCV64.path,List.map_cons,List.map_nil,okCons,empty]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · exact Or.inl (Or.inl ⟨rfl,c.localAt 144 (by decide) (by decide)⟩)
  · exact Or.inl (Or.inr (e.geometry.headerRead (k:=1344) (by decide)))
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · have h := e.geometry.topicRead (k:=0) hi (by decide)
    rw [show c.a.topic i + word 0 = c.a.topic i from BitVec.add_zero _] at h
    exact Or.inl (Or.inr h)
  · exact True.intro
  · exact Or.inl (Or.inr (e.geometry.topicRead (k:=8) hi (by decide)))
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact Or.inl (Or.inr (e.geometry.headerRead (k:=920) (by decide)))
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact Or.inl (Or.inl ⟨rfl,c.localAt 152 (by decide) (by decide)⟩)
  · exact True.intro
  · exact True.intro

private theorem pairSafe (e : Boundary c p s) :
    Safe c ((PeerTopicAt.RISCV64.trace c.pairCall).map pairObservation) := by
  simp only [PeerTopicAt.RISCV64.trace,PeerTopicAt.RISCV64.path,List.map_cons,List.map_nil,okCons,empty]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · exact Or.inl (Or.inr (e.geometry.headerRead (k:=1352) (by decide)))
  · exact Or.inl (Or.inl ⟨rfl,c.localAt 144 (by decide) (by decide)⟩)
  · change Allowed c (c.frame+144+8) 8
    rw [BitVec.add_assoc]
    exact .inl (.inl ⟨rfl,c.localAt 152 (by decide) (by decide)⟩)
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact Or.inl (Or.inr (e.geometry.headerRead (k:=1360) (by decide)))
  · exact True.intro
  · exact Or.inl (Or.inl ⟨rfl,c.localAt 160 (by decide) (by decide)⟩)
  · exact True.intro
  · exact True.intro

private theorem bodySafe (e : Boundary c p s) {i : Nat} (hi : i < c.a.q.topicCount) : Safe c (bodyEvents c i) := by
  have f144 : Allowed c (c.frame + word 144) 8 :=
    .inl (.inl ⟨rfl,c.localAt 144 (by decide) (by decide)⟩)
  have f152 : Allowed c (c.frame + word 152) 8 :=
    .inl (.inl ⟨rfl,c.localAt 152 (by decide) (by decide)⟩)
  have f160 : Allowed c (c.frame + word 160) 8 :=
    .inl (.inl ⟨rfl,c.localAt 160 (by decide) (by decide)⟩)
  have f168 : Allowed c (c.frame + word 168) 8 :=
    .inl (.inl ⟨rfl,c.localAt 168 (by decide) (by decide)⟩)
  have x0 : Allowed c (c.a.cell i + 0) 8 :=
    .inl (.inr (e.geometry.cellRead (k:=0) hi (by decide)))
  have x8 : Allowed c (c.a.cell i + 8) 8 :=
    .inl (.inr (e.geometry.cellRead (k:=8) hi (by decide)))
  have x24 : Allowed c (c.a.cell i + 24) 8 :=
    .inl (.inr (e.geometry.cellRead (k:=24) hi (by decide)))
  have x32 : Allowed c (c.a.cell i + 32) 8 :=
    .inl (.inr (e.geometry.cellRead (k:=32) hi (by decide)))
  have x40 : Allowed c (c.a.cell i + 40) 8 :=
    .inl (.inr (e.geometry.cellRead (k:=40) hi (by decide)))
  have x48 : Allowed c (c.a.cell i + 48) 8 :=
    .inl (.inr (e.geometry.cellRead (k:=48) hi (by decide)))
  have p0 : Allowed c (c.a.params i + 0) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=0) hi (by decide)))
  have p8 : Allowed c (c.a.params i + 8) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=8) hi (by decide)))
  have p16 : Allowed c (c.a.params i + 16) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=16) hi (by decide)))
  have p24 : Allowed c (c.a.params i + 24) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=24) hi (by decide)))
  have p32 : Allowed c (c.a.params i + 32) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=32) hi (by decide)))
  have p56 : Allowed c (c.a.params i + 56) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=56) hi (by decide)))
  have p72 : Allowed c (c.a.params i + 72) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=72) hi (by decide)))
  have p88 : Allowed c (c.a.params i + 88) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=88) hi (by decide)))
  have p104 : Allowed c (c.a.params i + 104) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=104) hi (by decide)))
  have p120 : Allowed c (c.a.params i + 120) 8 :=
    .inl (.inr (e.geometry.paramsRead (k:=120) hi (by decide)))
  simp only [bodyEvents, paramPath, paramArgsEvents, lookupEvents, pairPath, pairArgsEvents,
    pairReadEvents, activeEvents, testEvents, meshEvents, quantaEvents, timeEvents, timePath, min69Events,
    timeTermsEvents, meshBranchEvents, meshFieldsEvents, meshTermsEvents, contributionEvents,
    firstTermsEvents, failureTermsEvents, invalidTermsEvents, sumTopicEvents, parametersSafe e hi,
    pairSafe e, both,okCons,empty,choice,dataAt,Ok,true_and,and_true,ite_self,
    f144,f152,f160,f168,x0,x8,x24,x32,x40,x48,p0,p8,p16,p24,p32,p56,p72,p88,p104,p120]

private theorem loopSafe (e : Boundary c p s) (i n : Nat) (h : i+n ≤ c.a.q.topicCount) :
    Safe c (loopEvents c i n) := by
  induction n generalizing i with
  | zero => simp only [loopEvents,both,okCons,empty,choice,dataAt,Ok,true_and,and_true,ite_self]
  | succ n ih =>
    have b := bodySafe e (i:=i) (by omega)
    have l := ih (i+1) (by omega)
    simp only [loopEvents,advanceEvents,b,l,both,okCons,empty,choice,dataAt,Ok,true_and,and_true,ite_self]

theorem safe (e : Boundary c p s) : Safe c (events c) := by
  have clock : Allowed c (c.a.now + 0) 8 := .inl (.inr (.inr ⟨BitVec.add_zero _,rfl⟩))
  have output : Allowed c c.a.output 8 := .inr ⟨rfl,rfl⟩
  have loop := loopSafe e 0 c.a.q.topicCount (by omega)
  have f0 : Allowed c (c.frame + word 0) 8 :=
    .inl (.inl ⟨rfl,c.localAt 0 (by decide) (by decide)⟩)
  have f8 : Allowed c (c.frame + word 8) 8 :=
    .inl (.inl ⟨rfl,c.localAt 8 (by decide) (by decide)⟩)
  have f16 : Allowed c (c.frame + word 16) 8 :=
    .inl (.inl ⟨rfl,c.localAt 16 (by decide) (by decide)⟩)
  have f24 : Allowed c (c.frame + word 24) 8 :=
    .inl (.inl ⟨rfl,c.localAt 24 (by decide) (by decide)⟩)
  have f32 : Allowed c (c.frame + word 32) 8 :=
    .inl (.inl ⟨rfl,c.localAt 32 (by decide) (by decide)⟩)
  have f40 : Allowed c (c.frame + word 40) 8 :=
    .inl (.inl ⟨rfl,c.localAt 40 (by decide) (by decide)⟩)
  have f48 : Allowed c (c.frame + word 48) 8 :=
    .inl (.inl ⟨rfl,c.localAt 48 (by decide) (by decide)⟩)
  have f56 : Allowed c (c.frame + word 56) 8 :=
    .inl (.inl ⟨rfl,c.localAt 56 (by decide) (by decide)⟩)
  have f64 : Allowed c (c.frame + word 64) 8 :=
    .inl (.inl ⟨rfl,c.localAt 64 (by decide) (by decide)⟩)
  have f72 : Allowed c (c.frame + word 72) 8 :=
    .inl (.inl ⟨rfl,c.localAt 72 (by decide) (by decide)⟩)
  have f80 : Allowed c (c.frame + word 80) 8 :=
    .inl (.inl ⟨rfl,c.localAt 80 (by decide) (by decide)⟩)
  have f88 : Allowed c (c.frame + word 88) 8 :=
    .inl (.inl ⟨rfl,c.localAt 88 (by decide) (by decide)⟩)
  have f96 : Allowed c (c.frame + word 96) 8 :=
    .inl (.inl ⟨rfl,c.localAt 96 (by decide) (by decide)⟩)
  have f120 : Allowed c (c.frame + word 120) 8 :=
    .inl (.inl ⟨rfl,c.localAt 120 (by decide) (by decide)⟩)
  have f128 : Allowed c (c.frame + word 128) 8 :=
    .inl (.inl ⟨rfl,c.localAt 128 (by decide) (by decide)⟩)
  have f136 : Allowed c (c.frame + word 136) 8 :=
    .inl (.inl ⟨rfl,c.localAt 136 (by decide) (by decide)⟩)
  have F112 : Allowed c (c.frame + 112) 8 :=
    .inl (.inl ⟨rfl,c.localAt 112 (by decide) (by decide)⟩)
  have s920 : Allowed c (c.a.state + 920) 8 :=
    .inl (.inr (e.geometry.headerRead (k:=920) (by decide)))
  have s992 : Allowed c (c.a.state + 992) 8 :=
    .inl (.inr (e.geometry.headerRead (k:=992) (by decide)))
  have s1000 : Allowed c (c.a.state + 1000) 8 :=
    .inl (.inr (e.geometry.headerRead (k:=1000) (by decide)))
  have s1008 : Allowed c (c.a.state + 1008) 8 :=
    .inl (.inr (e.geometry.headerRead (k:=1008) (by decide)))
  have s1016 : Allowed c (c.a.state + 1016) 8 :=
    .inl (.inr (e.geometry.headerRead (k:=1016) (by decide)))
  have s1024 : Allowed c (c.a.state + 1024) 8 :=
    .inl (.inr (e.geometry.headerRead (k:=1024) (by decide)))
  have s1040 : Allowed c (c.a.state + 1040) 8 :=
    .inl (.inr (e.geometry.headerRead (k:=1040) (by decide)))
  have s1352 : Allowed c (c.a.state + 1352) 8 :=
    .inl (.inr (e.geometry.headerRead (k:=1352) (by decide)))
  have r120 : Allowed c (c.a.peer + 120) 8 :=
    .inl (.inr (e.geometry.peerRead (k:=120) (by decide)))
  have r128 : Allowed c (c.a.peer + 128) 8 :=
    .inl (.inr (e.geometry.peerRead (k:=128) (by decide)))
  simp only [events, computeEvents, beginEvents, saveEvents, allTopicEvents, loop, clock, output,
    indexPath, indexArgsEvents, indexReadEvents, globalEvents, capEvents, min113Events,
    appTermsEvents, saveTotalEvents, ipPath, ipArgsEvents, countSafe e, indexSafe e, restoreTotalEvents,
    ipEvents, excessEvents, ipTermsEvents, penaltyBranchEvents, penaltyFieldsEvents, penaltyTermsEvents,
    storeEvents, restoreEvents, both,okCons,empty,choice,dataAt,Ok,true_and,and_true,ite_self,
    f0,f8,f16,f24,f32,f40,f48,f56,f64,f72,f80,f88,f96,f120,f128,f136,F112,s920,s992,s1000,s1008,s1016,s1024,s1040,s1352,r120,r128]

end Libp2p.PeerScore.RISCV64
