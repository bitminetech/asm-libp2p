import Requirements.McShiftARM64Equal
import Proofs.McShiftARM64Unique
namespace Libp2p.McShift.ARM64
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
variable {r : Row} {rs : List Row}

theorem tracePublic : PublicTraceClaim := by
  intro b s t q es et a sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have sched (xs : List Row) : schedule b s q.cfg xs = schedule b t q.cfg xs := by
    induction xs with
    | nil => simp only [schedule,inspectCount,epilogue,frame,sp,count,a]
    | cons r rs ih =>
      have innerTrace := eventEq (x:=inner s) (y:=inner t) (b-45280) (dropRequest q.cfg r rs)
        a (show arg s = arg t by rw [arg,arg,frame,frame,sp]) (show frame s = frame t by rw [frame,frame,sp])
      rw [schedule,schedule,ih,innerTrace]
      simp only [inspectCount,inspectTime,takeRow,readIndex,readBase,loadIndex,wrapIndex,loadBase,mulBase,compareWindow,invoke,epilogue,frame,sp,count,a]
  exact ⟨_,_,left,right,by simp only [events,initial,frame,sp,sched]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,McDropTail.ARM64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · refine ⟨t,run,status,mods,?_⟩
    intro absent
    rw [mods,result,absent,finish,reference]
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩




end Libp2p.McShift.ARM64
