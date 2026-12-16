import Requirements.ScoreRejectedARM64Equal
import Proofs.ScoreRejectedARM64Loop
import Proofs.ScoreRejectedARM64Unique
import Proofs.ScoreRejectedARM64Read
namespace Libp2p.ScoreRejected.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Delivery} {rs : List Delivery}



theorem tracePublic : PublicTraceClaim := by
  intro b s t q es et a k sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have sched (xs : List Delivery) (p : Word) : schedule b s q.cfg p xs = schedule b t q.cfg p xs := by
    induction xs generalizing p with
    | nil => simp only [schedule,epilogue,frame,sp]
    | cons r rs ih =>
      have matchEvents := eventEq (x:=inner s) (y:=inner t) (b+2784) (charge q.cfg r)
        a (show arg s = arg t by rw [arg,arg,frame,frame,sp])
      rw [schedule,schedule,ih,matchEvents]
      simp only [invoke,resumeTrace,frame,sp]
  exact ⟨_,_,left,right,by simp only [events,initial,initTrace,frame,sp,k,sched]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,exc,_⟩ := verified e
    exact ⟨_,run,abi,mods,exc⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,ScoreInvalid.ARM64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,exc,_⟩ := verified e
  · exact ⟨t,run,status,mods,exc⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩





end Libp2p.ScoreRejected.ARM64
