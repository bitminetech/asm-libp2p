import Requirements.SeenExpireX86_64Equal
import Proofs.SeenExpireX86_64Unique
namespace Libp2p.SeenExpire.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Row} {xs : List Row}

theorem tracePublic : PublicTraceClaim := by
  intro r b s t q es et a d h sp cnt
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have sched (xs : List Row) : schedule b s q.cfg xs = schedule b t q.cfg xs := by
    induction xs with
    | nil => simp only [schedule,inspectCount,epilogue,frame,slot,sp,cnt]
    | cons x xs ih =>
      rw [schedule,schedule,ih]
      simp only [inspectCount,inspectTime,invoke,epilogue,frame,slot,sp,cnt,d,h,a,nested,SeenDropTail.X86_64.events,
        SeenDropTail.X86_64.prologue,IdxDel.X86_64.events]
  exact ⟨_,_,left,right,by simp only [events,initial,frame,slot,sp,sched]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,SeenDropTail.X86_64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · refine ⟨t,run,status,mods,?_⟩
    intro absent
    rw [mods,result,absent,finish,reference]
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩





end Libp2p.SeenExpire.X86_64
