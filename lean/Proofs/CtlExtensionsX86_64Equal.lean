import Requirements.CtlExtensionsX86_64Equal
import Proofs.BehaviourPenaltyX86_64Equal
import Proofs.CtlExtensionsX86_64Execution
namespace Libp2p.CtlExtensions.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

private theorem actual_steps {base : Val} {s t : Cpu} {trace : List BehaviourPenalty.X86_64.Event}
    (run : BehaviourPenalty.X86_64.Retires base trace s t) : BehaviourPenalty.X86_64.Runs base trace.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec _ running fetched => exact .step running fetched ih

private theorem runs_deterministic {base : Val} {n : Nat} {s t u : Cpu}
    (a : BehaviourPenalty.X86_64.Runs base n s t) (b : BehaviourPenalty.X86_64.Runs base n s u) : t = u := by
  induction a generalizing u with
  | refl => cases b; rfl
  | step _ fetchA _ ih =>
    cases b with
    | step _ fetchB tail =>
      have instructionsEqual := Option.some.inj (fetchA.symm.trans fetchB)
      cases instructionsEqual
      exact ih tail

theorem bodyUnique (x : BehaviourPenalty.X86_64.Run b s t) (y : BehaviourPenalty.X86_64.Run b s u) : t = u :=
  runs_deterministic (actual_steps x) (actual_steps y)

theorem sameLength {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

theorem unique {xs ys : List Round} (e : Boundary r b s q)
    (x : Execution r b s t q xs) (y : Execution r b s u q ys) : t = u := by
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
  exact segment_unique x.1 y.1 e.externalReturn x.2 y.2

theorem cost {xs : List Round} (s : Cpu) (b : Word) (sch : Schedule q xs) :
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

theorem bound {xs : List Round} (b : Word) (s : Cpu) (sch : Schedule q xs) :
    (tracePair b s q xs).1.length + (tracePair b s q xs).2.length ≤ 24 + 580 * (q.input.length+1) := by
  unfold tracePair
  split
  · have pre : (penaltyPath.map (event b s q 0)).length ≤ 8 := by rw [List.length_map];decide
    have post : (extra b s q).length ≤ 16 := by simp [extra,BehaviourPenalty.X86_64.path]
    dsimp only
    omega
  exact Nat.add_zero _ ▸ cost s b sch

theorem verified {xs : List Round} (sch : Schedule q xs) (e : Boundary r b s q) :
    ∃ t, Execution r b s t q xs ∧ ABI b s t q ∧ t.regs.rax = 0 ∧
      t.mem = result s q ∧ FlagsResult s t q ∧ Footprint s t q := by
  by_cases h : repeated q
  · obtain ⟨v,first,ready⟩ := penalty e h
    have ent := e.update h v ready
    have ref : BehaviourPenalty.X86_64.ReferenceClaim := BehaviourPenalty.X86_64.equal.reference
    have abi : BehaviourPenalty.X86_64.ABIClaim := BehaviourPenalty.X86_64.equal.abi
    have safe : BehaviourPenalty.X86_64.MemoryClaim := BehaviourPenalty.X86_64.equal.memorySafety
    obtain ⟨t,run,zero,mem,_,fp⟩ := ref _ _ ent
    obtain ⟨x,rx,pc,stack,ms,regs⟩ := abi _ _ ent
    obtain ⟨y,ry,frame,_⟩ := safe _ _ ent
    have hx := bodyUnique rx run
    have hy := bodyUnique ry run
    subst x y
    obtain ⟨mv,_,runv,sp,p,d,kept⟩ := ready
    have one := e.unit
    have old := e.counter
    have val : BehaviourPenalty.X86_64.inputWord v = 1 := by
      rw [BehaviourPenalty.X86_64.inputWord,mv,d]; exact one
    have res : BehaviourPenalty.X86_64.result v = increment .x86_64 q := by
      rw [BehaviourPenalty.X86_64.result,val,BehaviourPenalty.X86_64.counterWord,mv,p]
      exact congrArg (fun x => BehaviourPenalty.update .x86_64 x 1) old
    refine ⟨t,⟨sch,?_⟩,?_,zero,?_,?_,?_⟩
    · rw [if_pos h]
      refine ⟨v,first,run,?_⟩
      rw [BehaviourPenalty.X86_64.callTrace,val,d,p,sp]; rfl
    · rw [ABI,if_pos h]
      rw [mv,sp] at pc
      exact ⟨pc,by rw [stack,sp]; rfl,ms,v,⟨mv,ent.pc,runv,sp,p,d,kept⟩,regs⟩
    · rw [mem,BehaviourPenalty.X86_64.referenceMemory,res,mv,p,result,reference,if_pos h] <;> rfl
    · rw [FlagsResult,if_pos h,fp,res,kept.2.2.2.2.2.2.2.2.2.1]
    · intro a outside
      rw [← mv]
      exact frame a (by
        rw [p]
        intro ha; apply outside
        apply actionPart 32 (by decide)
        obtain ⟨j,hj⟩ := ha
        exact ⟨j.val,j.isLt,hj⟩)
  obtain ⟨u,run,seg,abi,zero,mem,foot⟩ := executeScan h e sch
  refine ⟨u,⟨sch,?_⟩,by rw [ABI,if_neg h];exact abi,zero,mem,?_,foot⟩
  · rw [if_neg h]
    exact ⟨seg,abi.2.1⟩
  · rw [FlagsResult,if_neg h]
    exact abi.1.2.2.2.2.2.2.2.2.2.1

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q e f ms src stack
  obtain ⟨xs,sch⟩ := schedule e.valid
  obtain ⟨x,left,_⟩ := verified sch e
  obtain ⟨y,right,_⟩ := verified sch f
  refine ⟨xs,x,y,left,right,?_⟩
  have same (j : Nat) : event b s q j = event b t q j := by
    funext i
    simp only [event,ms,src,stack]
  have blocks : blockTrace b s q = blockTrace b t q := by
    funext l
    rw [blockTrace,blockTrace,same]
  have rounds : roundTrace b s q = roundTrace b t q := by
    funext l
    rw [roundTrace,roundTrace,blocks,same]
  simp only [tracePair,events,rounds,same,extra,ms,src,stack]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified sch e
    exact ⟨xs,_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨_,run,abi,_,mods,fp,_⟩ := verified sch e
    exact ⟨xs,_,run,abi,fp,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,BehaviourPenalty.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨t,run,abi,status,mods,fp,_⟩ := verified sch e
  · exact ⟨xs,t,run,status,mods,fp⟩
  · exact ⟨xs,t,run,abi⟩
  · exact ⟨xs,t,run,bound b s sch,fun _ _ other => unique e other run⟩
  · exact ⟨xs,t,run,status,mods⟩

end Libp2p.CtlExtensions.X86_64
