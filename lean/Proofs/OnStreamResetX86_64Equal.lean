import Proofs.OnStreamResetX86_64Memory
import Proofs.OnStreamResetX86_64Verified
namespace Libp2p.OnStreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have child : StreamReset.X86_64.events (b+400) (seed b s q) q.reset =
      StreamReset.X86_64.events (b+400) (seed b t q) q.reset := by
    apply traceEq
    · exact same
    · change frame s = frame t
      simp [frame,stack]
    · change link s = link t
      simp [link,frame,stack]
  exact ⟨_,_,left,right,by simp only [events,child,before,resume,link,frame,same,input,stack]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound run,fun f h hx => HeapFree.writeBound ((e.valid.queue f).members h hx).valid,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩




end Libp2p.OnStreamReset.X86_64
