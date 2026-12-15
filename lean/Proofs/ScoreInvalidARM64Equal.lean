import Requirements.ScoreInvalidARM64Equal
import Proofs.BehaviourPenaltyARM64Equal
import Proofs.ScoreInvalidARM64Found
import Proofs.ScoreInvalidARM64Disabled
import Proofs.ScoreInvalidARM64Empty
import Proofs.ScoreInvalidARM64Absent
namespace Libp2p.ScoreInvalid.ARM64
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

theorem unique (x : Execution b s t q) (y : Execution b s u q) : t = u := by
  obtain ⟨v,x,hx⟩ := x
  obtain ⟨w,y,hy⟩ := y
  have eq := segment_unique x y rfl
  subst w
  by_cases h : active q
  · rw [if_pos h] at hx hy
    exact bodyUnique hx.1 hy.1
  rw [if_neg h] at hx hy
  exact hx.trans hy.symm

theorem bound (b : Word) (s : State) (q : Request) :
    (events b s q).1.length + (events b s q).2.length ≤ 40 := by
  have pre : (visits b s q).length ≤ 23 := by
    unfold visits route
    repeat' split
    all_goals simp
  have post : (extra b s q).length ≤ 16 := by simp [extra]
  simp only [events]
  split
  · omega
  rw [List.length_nil]; omega

theorem verified (e : CallBoundary b s q) :
    ∃ t, Execution b s t q ∧ ABI b s t q ∧ ptr t = 0 ∧
      t.mem = result s q ∧ FlagsResult s t q ∧ Footprint s t q := by
  by_cases h : active q
  · obtain ⟨hsc,hu,hf⟩ := (outcome q).mp h
    obtain ⟨v,first,ready⟩ := found e hsc hu hf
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
    obtain ⟨_,_,one,_,_,_,_,_,_,old⟩ := e.fields
    change v.readReg64 .x0 = cell (ptr s) q at p
    change v.readReg64 .x1 = arg s + 16 at d
    have val : BehaviourPenalty.ARM64.inputWord v = 1 := by
      unfold BehaviourPenalty.ARM64.inputWord
      change v.mem.read64 (v.readReg64 .x1) = 1
      rw [mv,d]; exact one
    have res : BehaviourPenalty.ARM64.result v = increment .arm64 q := by
      rw [BehaviourPenalty.ARM64.result,val,BehaviourPenalty.ARM64.counterWord,mv,p]
      exact congrArg (fun x => BehaviourPenalty.update .arm64 x 1) old
    refine ⟨t,⟨v,first,?_⟩,?_,zero,?_,?_,?_⟩
    · rw [if_pos h]
      refine ⟨run,?_⟩
      unfold BehaviourPenalty.ARM64.callTrace extra
      rw [p]
      exact congrArg (fun x => (List.range 7).map (BehaviourPenalty.ARM64.traceAt (b+88) x (cell (ptr s) q))) d
    · rw [ABI,if_pos h]
      exact ⟨pc.trans (kept 30 (by decide)),stack.trans sp,ms.trans (runv.trans e.running.symm),v,
        ⟨mv,ent.pc,runv,sp,p,d,fps,env,kept⟩,gr,vr⟩
    · rw [mem,BehaviourPenalty.ARM64.referenceMemory,res,mv,p,result,reference,if_pos h] <;> rfl
    · rw [FlagsResult,if_pos h,fp,res,fps]
    · refine ⟨by rw [← mv]; exact perm,?_⟩
      intro a outside
      rw [← mv]
      exact frame a (by rw [p]; exact fun ha => outside ⟨h,ha⟩)
  have miss : ∃ u, Segment b s (visits b s q) u ∧ Preserved s u ∧
      ptr u = 0 ∧ u.mem = s.mem := by
    by_cases hsc : enabled q
    · by_cases hu : occupied q
      · exact absent e hsc hu (fun hf => h ((outcome q).mpr ⟨hsc,hu,hf⟩))
      exact empty e hsc hu
    exact disabled e hsc
  obtain ⟨u,step,abi,st,mem⟩ := miss
  refine ⟨u,⟨u,step,by rw [if_neg h]⟩,by rw [ABI,if_neg h]; exact abi,st,?_,?_,?_⟩
  · simpa [result,reference,h] using mem
  · rw [FlagsResult,if_neg h]
    have eq := congrArg State.fpsr abi.2.1; exact eq
  · simp [Footprint,mem]

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et a d
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,visits,extra,a,d]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,fp,_⟩ := verified e
    exact ⟨_,run,abi,fp,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,BehaviourPenalty.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,fp,_⟩ := verified e
  · exact ⟨t,run,status,mods,fp,outcome q⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.ScoreInvalid.ARM64
