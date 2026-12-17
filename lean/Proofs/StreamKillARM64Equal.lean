import Requirements.StreamKillARM64Equal
import Proofs.StreamKillARM64Verify
namespace Libp2p.StreamKill.ARM64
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
  obtain ⟨_,_,i,_,m,f⟩ := a
  obtain ⟨_,_,j,_,n,g⟩ := d
  cases segment_unique i j rfl
  cases StreamFree.ARM64.chainUnique m n
  exact segment_unique f g rfl

theorem pathBound (q : Request) : (path q).length ≤ 46 := by
  unfold path
  repeat' split
  all_goals decide

theorem atCall (e : CallBoundary b s q) (part : Segment b s (entry b s q) t) :
    ptr t = ptr s ∧ arg t = arg s ∧ t.sp = frame s := by
  obtain ⟨loc,tr,_,_,p,a,sp,_⟩ := check e
  have h : Segment b s (entry b s q) (roll b s (path q)) := tr ▸ loc.run
  cases segment_unique h part rfl
  exact ⟨p,a,sp⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et p a sp act
  obtain ⟨x,left,_⟩ := verified es
  obtain ⟨y,right,_⟩ := verified et
  obtain ⟨m,n,first,cl,l,last⟩ := left
  obtain ⟨u,v,start,cr,g,finish⟩ := right
  obtain ⟨p1,a1,sp1⟩ := atCall es first
  obtain ⟨p2,a2,sp2⟩ := atCall et start
  have pub : StreamFree.ARM64.Public m u q.free q.free :=
    ⟨p1.trans (p.trans p2.symm),a1.trans (a.trans a2.symm),
      sp1.trans ((show frame s = frame t by unfold frame; rw [sp]).trans sp2.symm),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨records,one,two⟩ := StreamFree.ARM64.sameChain pub l g
  refine ⟨x,y,records,⟨m,n,first,cl,l,last⟩,⟨u,v,start,cr,g,finish⟩,?_,?_,
    ⟨m,n,first,one,last⟩,⟨u,v,start,two,finish⟩⟩
  · apply List.map_congr_left
    intro k _
    simp only [event,frame,p,a,sp,act]
  · simp only [exitPath,frame,sp]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,StreamFree.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamFree.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,z,m,_⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · refine ⟨t,run,fun _ other => unique other run,?_⟩
    obtain ⟨u,v,first,_,inner,last⟩ := run
    obtain ⟨records,obs,cost⟩ := StreamFree.ARM64.observe inner
    refine ⟨records,⟨u,v,first,obs,last⟩,?_⟩
    simp only [entry,List.length_map,show (exitPath b s).length = 2 from rfl]
    have lim := Nat.le_trans cost (StreamFree.ARM64.routeLimit q.free)
    have := pathBound q
    unfold Request.reset
    omega
  · exact ⟨t,run,z,m⟩

end Libp2p.StreamKill.ARM64
