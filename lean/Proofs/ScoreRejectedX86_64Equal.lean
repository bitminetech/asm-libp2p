import Requirements.ScoreRejectedX86_64Equal
import Proofs.ScoreRejectedX86_64Loop
import Proofs.ScoreRejectedX86_64Unique
import Proofs.ScoreRejectedX86_64Read
namespace Libp2p.ScoreRejected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}



theorem tracePublic : PublicTraceClaim := by
  intro r b s t q es et a k sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have sched (xs : List Delivery) (p : Word) : schedule b s q.cfg p xs = schedule b t q.cfg p xs := by
    induction xs generalizing p with
    | nil => simp only [schedule,epilogue,frame,sp,slot]
    | cons x xs ih =>
      have matchEvents := eventEq (x:=nested s) (y:=nested t) (b+2880) (charge q.cfg x)
        a (show arg s = arg t by rw [arg,arg,slot,slot,sp]) (show frame s = frame t by rw [frame,frame,sp])
      rw [schedule,schedule,ih,matchEvents]
      simp only [invoke,resumeTrace,frame,slot,sp]
  exact ⟨_,_,left,right,by simp only [events,initial,initTrace,frame,slot,sp,k,sched]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,exc,_⟩ := verified e
    exact ⟨_,run,abi,mods,exc⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,ScoreInvalid.X86_64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,exc,_⟩ := verified e
  · exact ⟨t,run,status,mods,exc⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩





end Libp2p.ScoreRejected.X86_64
