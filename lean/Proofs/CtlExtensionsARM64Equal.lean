import Requirements.CtlExtensionsARM64Equal
import Proofs.BehaviourPenaltyARM64Equal
import Proofs.CtlExtensionsARM64Execution
namespace Libp2p.CtlExtensions.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open VarintLength.ARM64 (StepsN)
private theorem actual_steps {p : Program} {s t : State} {trace : List BehaviourPenalty.ARM64.Access}
    (run : BehaviourPenalty.ARM64.Retires p trace s t) : StepsN p trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec running fetched _ _ => exact .step (.exec running fetched) ih

set_option linter.unusedSimpArgs false in
private theorem deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (BehaviourPenalty.ARM64.program base) n s left) (b : StepsN (BehaviourPenalty.ARM64.program base) n s right) : left = right := by
  have noHooks (pc : BitVec 64) : (BehaviourPenalty.ARM64.program base).externAt? pc = none := rfl
  induction a generalizing right with
  | refl => cases b; rfl
  | step one _ ih =>
    cases b with
    | step other tail =>
      apply ih
      have oneStep {a l r : State} (x : Step (BehaviourPenalty.ARM64.program base) a l) (y : Step (BehaviourPenalty.ARM64.program base) a r) : l = r := by
        cases x <;> cases y <;> simp_all [noHooks]
      exact (oneStep one other).symm ▸ tail

theorem bodyUnique (x : BehaviourPenalty.ARM64.Run b s t) (y : BehaviourPenalty.ARM64.Run b s u) : t = u :=
  deterministic b (actual_steps x) (actual_steps y)

theorem sameLength {b : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | step i pc live fetch grant rest ih =>
    cases g with
    | stop => simp at len
    | step j _ _ fetch' _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

theorem unique {xs ys : List Round} (e : CallBoundary b s q)
    (x : Execution b s t q xs) (y : Execution b s u q ys) : t = u := by
  obtain ⟨_,x⟩ := x
  obtain ⟨_,y⟩ := y
  by_cases h : repeated q
  · rw [if_pos h] at x y
    obtain ⟨v,x,hx⟩ := x
    obtain ⟨w,y,hy⟩ := y
    have eq := sameLength x y rfl
    subst w
    exact bodyUnique hx.1 hy.1
  rw [if_neg h] at x y
  exact segment_unique x.1 y.1 e.returnOutside x.2 y.2

theorem cost {xs : List Round} (s : State) (b : Word) (sch : Schedule q xs) :
    (events b s q xs).length ≤ 24 + 580 * (q.input.length + 1) := by
  have bound (ys : List Label) : (ys.flatMap (blockTrace b s q)).length ≤ 24*ys.length := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have small : (blockTrace b s q l).length ≤ 24 := by
        rw [blockTrace,List.length_map]
        cases l.block <;> decide
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have small (ls : List Label) (d : Decision) (h : ls.length ≤ 23) :
      (roundTrace b s q ⟨ls,d⟩).length ≤ 580 := by
    have hd : (decidePath d).length ≤ 18 := by cases d <;> decide
    have := bound ls
    simp only [roundTrace,List.length_append,List.length_map]
    omega
  have total {n f prev ys v} (p : Search q n f prev ys v) :
      (ys.flatMap (roundTrace b s q)).length ≤ 580 * ys.length := by
    induction p with
    | @done _ _ ls _ _ _ _ h _ =>
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
        List.length_nil,Nat.zero_add,Nat.mul_one] using small ls .absent h
    | @more _ _ ls _ _ d _ _ _ _ _ h _ _ _ ih =>
      have := small ls d h
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have hx := total sch.1
  have := sch.2
  have endCost : (endPath (lastValue q)).length ≤ 8 := by unfold endPath; split <;> decide
  simp only [events,List.length_append,List.length_map,startPath,List.length_cons,List.length_nil]
  omega

theorem bound {xs : List Round} (b : Word) (s : State) (sch : Schedule q xs) :
    (tracePair b s q xs).1.length + (tracePair b s q xs).2.length ≤ 24 + 580 * (q.input.length+1) := by
  unfold tracePair
  split
  · have pre : (penaltyPath.map (event b s q 0)).length ≤ 8 := by rw [List.length_map];decide
    have post : (extra b s q).length ≤ 16 := by simp [extra]
    dsimp only
    omega
  exact Nat.add_zero _ ▸ cost s b sch

theorem verified {xs : List Round} (sch : Schedule q xs) (e : CallBoundary b s q) :
    ∃ t, Execution b s t q xs ∧ ABI b s t q ∧ ptr t = 0 ∧
      t.mem = result s q ∧ FlagsResult s t q ∧ Footprint s t q := by
  by_cases h : repeated q
  · obtain ⟨v,first,ready⟩ := penalty e h
    have ent := e.update h v ready
    have ref : BehaviourPenalty.ARM64.ReferenceClaim := BehaviourPenalty.ARM64.equal.reference
    have abi : BehaviourPenalty.ARM64.ABIClaim := BehaviourPenalty.ARM64.equal.abi
    have safe : BehaviourPenalty.ARM64.MemoryClaim := BehaviourPenalty.ARM64.equal.memorySafety
    obtain ⟨t,run,zero,mem,_,fp⟩ := ref _ _ ent
    obtain ⟨x,rx,pc,stack,ms,gr,vr⟩ := abi _ _ ent
    obtain ⟨y,ry,frame,perm,_⟩ := safe _ _ ent
    have hx := bodyUnique rx run
    have hy := bodyUnique ry run
    subst x y
    obtain ⟨mv,_,runv,sp,p,d,fps,env,kept⟩ := ready
    have one := e.unit
    have old := e.counter
    change v.readReg64 .x0 = arg s + 32 at p
    change v.readReg64 .x1 = arg s + 24 at d
    have val : BehaviourPenalty.ARM64.inputWord v = 1 := by
      unfold BehaviourPenalty.ARM64.inputWord
      change v.mem.read64 (v.readReg64 .x1) = 1
      rw [mv,d]; exact one
    have res : BehaviourPenalty.ARM64.result v = increment .arm64 q := by
      rw [BehaviourPenalty.ARM64.result,val,BehaviourPenalty.ARM64.counterWord,mv,p]
      exact congrArg (fun x => BehaviourPenalty.update .arm64 x 1) old
    refine ⟨t,⟨sch,?_⟩,?_,zero,?_,?_,?_⟩
    · rw [if_pos h]
      refine ⟨v,first,run,?_⟩
      unfold BehaviourPenalty.ARM64.callTrace extra
      rw [p]
      exact congrArg (fun x => (List.range 7).map (BehaviourPenalty.ARM64.traceAt (b+412) x (arg s + 32))) d
    · rw [ABI,if_pos h]
      exact ⟨pc.trans (kept 30 (by decide)),stack.trans sp,ms.trans (runv.trans e.running.symm),v,
        ⟨mv,ent.pc,runv,sp,p,d,fps,env,kept⟩,gr,vr⟩
    · rw [mem,BehaviourPenalty.ARM64.referenceMemory,res,mv,p,result,reference,if_pos h] <;> rfl
    · rw [FlagsResult,if_pos h,fp,res,fps]
    · refine ⟨by rw [← mv]; exact perm,?_⟩
      intro a outside
      rw [← mv]
      exact frame a (by
        rw [p]
        intro ha; apply outside
        apply actionPart 32 (by decide)
        obtain ⟨j,hj⟩ := ha
        exact ⟨j,hj⟩)
  obtain ⟨u,run,seg,abi,zero,mem,foot⟩ := executeScan h e sch
  refine ⟨u,⟨sch,?_⟩,by rw [ABI,if_neg h];exact abi,zero,mem,?_,foot⟩
  · rw [if_neg h]
    exact ⟨seg,abi.1⟩
  · rw [FlagsResult,if_neg h]
    have fp := congrArg State.fpsr abi.2.1
    exact fp

theorem publicTrace : PublicTraceClaim := by
  intro b s t q e f ms src
  obtain ⟨xs,sch⟩ := schedule e.valid
  obtain ⟨x,left,_⟩ := verified sch e
  obtain ⟨y,right,_⟩ := verified sch f
  refine ⟨xs,x,y,left,right,?_⟩
  have same (j : Nat) : event b s q j = event b t q j := by
    funext i
    simp only [event,ms,src]
  have blocks : blockTrace b s q = blockTrace b t q := by
    funext l
    rw [blockTrace,blockTrace,same]
  have rounds : roundTrace b s q = roundTrace b t q := by
    funext l
    rw [roundTrace,roundTrace,blocks,same]
  simp only [tracePair,events,rounds,same,extra,ms,src]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified sch e
    exact ⟨xs,_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨_,run,abi,_,mods,fp,_⟩ := verified sch e
    exact ⟨xs,_,run,abi,fp,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,BehaviourPenalty.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨t,run,abi,status,mods,fp,_⟩ := verified sch e
  · exact ⟨xs,t,run,status,mods,fp⟩
  · exact ⟨xs,t,run,abi⟩
  · exact ⟨xs,t,run,bound b s sch,fun _ _ other => unique e other run⟩
  · exact ⟨xs,t,run,status,mods⟩

end Libp2p.CtlExtensions.ARM64
