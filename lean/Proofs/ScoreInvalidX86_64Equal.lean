import Requirements.ScoreInvalidX86_64Equal
import Proofs.BehaviourPenaltyX86_64Equal
import Proofs.ScoreInvalidX86_64Found
import Proofs.ScoreInvalidX86_64Disabled
import Proofs.ScoreInvalidX86_64Empty
import Proofs.ScoreInvalidX86_64Absent
namespace Libp2p.ScoreInvalid.X86_64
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

theorem unique (x : Execution r b s t q) (y : Execution r b s u q) : t = u := by
  obtain ⟨v,x,hx⟩ := x
  obtain ⟨w,y,hy⟩ := y
  have eq := segment_unique x y rfl
  subst w
  by_cases h : active q
  · rw [if_pos h] at hx hy
    exact bodyUnique hx.1 hy.1
  rw [if_neg h] at hx hy
  exact hx.trans hy.symm

theorem bound (b : Word) (s : Cpu) (q : Request) :
    (events b s q).1.length + (events b s q).2.length ≤ 40 := by
  have pre : (visits b s q).length ≤ 23 := by
    unfold visits route
    repeat' split
    all_goals simp
  have post : (extra b s q).length ≤ 16 := by simp [extra,BehaviourPenalty.X86_64.path]
  simp only [events]
  split
  · omega
  rw [List.length_nil]; omega

theorem verified (e : Boundary r b s q) :
    ∃ t, Execution r b s t q ∧ ABI b s t q ∧ t.regs.rax = 0 ∧
      t.mem = result s q ∧ FlagsResult s t q ∧ Footprint s t q := by
  by_cases h : active q
  · obtain ⟨hsc,hu,hf⟩ := (outcome q).mp h
    obtain ⟨v,first,ready⟩ := found e hsc hu hf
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
    obtain ⟨_,_,one,_,_,_,_,_,_,old⟩ := e.fields
    have val : BehaviourPenalty.X86_64.inputWord v = 1 := by
      rw [BehaviourPenalty.X86_64.inputWord,mv,d]; exact one
    have res : BehaviourPenalty.X86_64.result v = increment .x86_64 q := by
      rw [BehaviourPenalty.X86_64.result,val,BehaviourPenalty.X86_64.counterWord,mv,p]
      exact congrArg (fun x => BehaviourPenalty.update .x86_64 x 1) old
    refine ⟨t,⟨v,first,?_⟩,?_,zero,?_,?_,?_⟩
    · rw [if_pos h]
      refine ⟨run,?_⟩
      rw [BehaviourPenalty.X86_64.callTrace,val,d,p,sp]; rfl
    · rw [ABI,if_pos h]
      rw [mv,sp] at pc
      exact ⟨pc,by rw [stack,sp]; rfl,ms,v,⟨mv,ent.pc,runv,sp,p,d,kept⟩,regs⟩
    · rw [mem,BehaviourPenalty.X86_64.referenceMemory,res,mv,p,result,reference,if_pos h] <;> rfl
    · rw [FlagsResult,if_pos h,fp,res,kept.2.2.2.2.2.2.2.2.2.1]
    · intro a outside
      rw [← mv]
      exact frame a (by rw [p]; exact fun ha => outside ⟨h,ha⟩)
  have miss : ∃ u, Segment r b s (visits b s q) u ∧ Preserved s u ∧
      u.regs.rax = 0 ∧ u.mem = s.mem := by
    by_cases hsc : enabled q
    · by_cases hu : occupied q
      · exact absent e hsc hu (fun hf => h ((outcome q).mpr ⟨hsc,hu,hf⟩))
      exact empty e hsc hu
    exact disabled e hsc
  obtain ⟨u,step,abi,st,mem⟩ := miss
  refine ⟨u,⟨u,step,by rw [if_neg h]⟩,by rw [ABI,if_neg h]; exact abi,st,?_,?_,?_⟩
  · simpa [result,reference,h] using mem
  · rw [FlagsResult,if_neg h]
    exact abi.1.2.2.2.2.2.2.2.2.2.1
  · simp [Footprint,mem]

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et a d sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,visits,extra,a,d,sp]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,fp,_⟩ := verified e
    exact ⟨_,run,abi,fp,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,BehaviourPenalty.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,fp,_⟩ := verified e
  · exact ⟨t,run,status,mods,fp,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.ScoreInvalid.X86_64
