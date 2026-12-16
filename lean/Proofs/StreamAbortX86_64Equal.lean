import Requirements.StreamAbortX86_64Equal
import Proofs.StreamAbortX86_64Verify
namespace Libp2p.StreamAbort.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem unique (a : Run r b s t q) (d : Run r b s u q) : t = u := by
  obtain ⟨_,_,i,m,f⟩ := a
  obtain ⟨_,_,j,n,g⟩ := d
  cases segment_unique i j rfl
  cases StreamReset.X86_64.unique m n
  exact segment_unique f g rfl

theorem pathBound (q : Request) : (path q).length ≤ 43 := by
  unfold path
  repeat' split
  all_goals decide

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et p a sp act
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have same := streamEvents (b:=b+160) (q:=q.reset) (s:=nested b s q) (t:=nested b t q)
    (by exact p) (by exact a) (by change frame s = frame t; unfold frame; rw [sp])
  refine ⟨_,_,left,right,?_⟩
  have front : entry b s q = entry b t q := by
    apply List.map_congr_left
    intro k _
    simp only [event,ptr,arg,actions,frame,p,a,sp,act]
  simp only [events,front,same,exitPath,frame,sp]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,foot,safe,_⟩ := verified e
    exact ⟨_,run,foot,StreamReset.X86_64.equal,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamReset.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,z,m,_,_,lim⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · refine ⟨t,run,?_,fun _ other => unique other run⟩
    simp only [events,entry,List.length_map,List.length_append,show (exitPath b s).length = 2 from rfl]
    have := pathBound q
    omega
  · exact ⟨t,run,z,m⟩

end Libp2p.StreamAbort.X86_64
