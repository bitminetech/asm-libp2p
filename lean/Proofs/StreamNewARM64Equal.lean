import Proofs.StreamNewARM64Timing
import Proofs.StreamNewARM64Bound
namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem publicTrace : PublicTraceClaim := by
  intro b s t q r es et layout sl co hd p a o sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have f : frame s = frame t := by rw [frame,frame,sp]
  have off : q.streams.offset = r.streams.offset := layout.1
  have pr : previous q = previous r := by rw [previous,previous,off,hd]
  refine ⟨_,_,left,right,?_,?_⟩
  · have ev : event b s q = event b t r := by
      funext i
      simp only [event,co,pr,sl,p,a,o,f]
    simp only [stages,ev,sl,hd]
  · change AllocSlot.ARM64.publicTrace _ (frame s+40) (ptr s) (out s) q.table =
      AllocSlot.ARM64.publicTrace _ (frame t+40) (ptr t) (out t) r.table
    simp only [AllocSlot.ARM64.publicTrace,AllocSlot.ARM64.loopTrace,AllocSlot.stride,
      layout.1,layout.2.1,layout.2.2,f,p,o]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,AllocSlot.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨timing,
    AllocSlot.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,z,m,_⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,z,m⟩


end Libp2p.StreamNew.ARM64
