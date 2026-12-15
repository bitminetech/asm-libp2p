import Proofs.OnStreamResetARM64Memory
import Proofs.OnStreamResetARM64Verified
namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have child : StreamReset.ARM64.events (b+464) (seed b s q) q.reset =
      StreamReset.ARM64.events (b+464) (seed b t q) q.reset := by
    apply traceEq
    · exact same
    · change frame s+16 = frame t+16
      simp [frame,stack]
    · change frame s = frame t
      simp [frame,stack]
  exact ⟨_,_,left,right,by simp only [events,child,before,resume,frame,same,input,stack]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound run,fun f h hx => HeapFree.writeBound ((e.valid.queue f).members h hx).valid,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.OnStreamReset.ARM64
