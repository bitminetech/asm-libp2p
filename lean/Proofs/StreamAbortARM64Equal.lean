import Requirements.StreamAbortARM64Equal
import Proofs.StreamAbortARM64Verify
namespace Libp2p.StreamAbort.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem unique (a : Run b s t q) (d : Run b s u q) : t = u := by
  obtain ⟨_,_,i,m,f⟩ := a
  obtain ⟨_,_,j,n,g⟩ := d
  cases segment_unique i j rfl
  cases StreamReset.ARM64.unique m n
  exact segment_unique f g rfl

theorem pathBound (q : Request) : (path q).length ≤ 43 := by
  unfold path
  repeat' split
  all_goals decide

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et p a sp act
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have same := streamEvents (b:=b+176) (q:=q.reset) (s:=nested b s q) (t:=nested b t q)
    (by exact p) (by exact a) (by change frame s = frame t; unfold frame; rw [sp])
  refine ⟨_,_,left,right,?_⟩
  have front : entry b s q = entry b t q := by
    apply List.map_congr_left
    intro k _
    simp only [event,frame,p,a,sp,act]
  simp only [events,front,same,exitPath,frame,sp]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,foot,safe,_⟩ := verified e
    exact ⟨_,run,foot,StreamReset.ARM64.equal,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamReset.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,z,m,_,_,lim⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · refine ⟨t,run,?_,fun _ other => unique other run⟩
    simp only [events,entry,List.length_map,List.length_append,show (exitPath b s).length = 2 from rfl]
    have := pathBound q
    omega
  · exact ⟨t,run,z,m⟩

end Libp2p.StreamAbort.ARM64
