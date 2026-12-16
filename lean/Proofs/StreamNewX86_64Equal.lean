import Proofs.StreamNewX86_64Timing
import Proofs.StreamNewX86_64Bound
namespace Libp2p.StreamNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem publicTrace : PublicTraceClaim := by
  intro rights b s t q r es et layout sl co hd p a o sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have f : frame s = frame t := by rw [frame,frame,sp]
  have l : link s = link t := by rw [link,link,f]
  have off : q.streams.offset = r.streams.offset := layout.1
  have pr : previous q = previous r := by rw [previous,previous,off,hd]
  refine ⟨_,_,left,right,?_,?_⟩
  · have ev : event b s q = event b t r := by
      funext i
      simp only [event,co,pr,sl,p,a,o,f,l,sp]
    simp only [stages,ev,sl,hd]
  · change AllocSlot.X86_64.publicTrace _ (frame s+24) (ptr s) (out s) (link s) q.table =
      AllocSlot.X86_64.publicTrace _ (frame t+24) (ptr t) (out t) (link t) r.table
    simp only [AllocSlot.X86_64.publicTrace,AllocSlot.X86_64.loopTrace,AllocSlot.stride,
      layout.1,layout.2.1,layout.2.2,link,f,p,o]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,AllocSlot.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨timing,
    AllocSlot.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,z,m,_⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,z,m⟩



end Libp2p.StreamNew.X86_64
