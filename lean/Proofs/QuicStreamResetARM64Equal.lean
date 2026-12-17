import Requirements.QuicStreamResetARM64Equal
import Proofs.QuicStreamResetARM64Verify
namespace Libp2p.QuicStreamReset.ARM64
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
  obtain ⟨x,y,i,m,f⟩ := a
  obtain ⟨z,w,j,n,g⟩ := d
  cases segment_unique i j rfl
  have same : y = w := by
    by_cases h : matched q
    · rw [if_pos h] at m n
      exact StreamKill.ARM64.unique m.2 n.2
    rw [if_neg h] at m n
    exact m.symm.trans n
  cases same
  exact segment_unique f g rfl

theorem pathBound (q : Request) : (path q).length ≤ 46 := by
  unfold path
  repeat' split
  all_goals decide

theorem atCall (_hit : matched q) (e : CallBoundary b s q) (part : Segment b s (entry b s q) t) :
    ptr t = ptr s ∧ arg t = arg s ∧ actions t = actions s ∧ t.sp = frame s := by
  obtain ⟨loc,tr,_,_,p,a,d,sp,_⟩ := check e
  have h : Segment b s (entry b s q) (roll b s (path q)) := tr ▸ loc.run
  cases segment_unique h part rfl
  exact ⟨p,a,d,sp⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et p a sp act
  obtain ⟨x,left,_⟩ := verified es
  obtain ⟨y,right,_⟩ := verified et
  have ent : entry b s q = entry b t q := by
    apply List.map_congr_left
    intro k _
    simp only [event,frame,p,a,sp,act]
  have done : exitPath b s = exitPath b t := by simp only [exitPath,frame,sp]
  obtain ⟨m,n,first,l,last⟩ := left
  obtain ⟨u,v,start,g,finish⟩ := right
  have firstRun : Run b s x q := ⟨m,n,first,l,last⟩
  have secondRun : Run b t y q := ⟨u,v,start,g,finish⟩
  by_cases hit : matched q
  case neg =>
    rw [if_neg hit] at l g
    exact ⟨x,y,⟨[],[],[]⟩,firstRun,secondRun,ent,done,
      ⟨m,n,first,by rw [if_neg hit]; exact ⟨l,rfl⟩,last⟩,
      ⟨u,v,start,by rw [if_neg hit]; exact ⟨g,rfl⟩,finish⟩⟩
  rw [if_pos hit] at l g
  obtain ⟨p1,a1,d1,sp1⟩ := atCall hit es first
  obtain ⟨p2,a2,d2,sp2⟩ := atCall hit et start
  obtain ⟨w,z,records,rw1,rw2,entryEq,exitEq,obs1,obs2⟩ := StreamKill.ARM64.publicTrace (b-4480) m u q.kill l.1 g.1
    (p1.trans (p.trans p2.symm)) (a1.trans (a.trans a2.symm))
    (sp1.trans ((show frame s = frame t by unfold frame; rw [sp]).trans sp2.symm))
    (d1.trans (act.trans d2.symm))
  cases StreamKill.ARM64.unique l.2 rw1
  cases StreamKill.ARM64.unique g.2 rw2
  exact ⟨x,y,⟨StreamKill.ARM64.entry (b-4480) m q.kill,records,StreamKill.ARM64.exitPath (b-4480) m⟩,
    firstRun,secondRun,ent,done,
    ⟨m,n,first,by rw [if_pos hit]; exact ⟨rfl,rfl,obs1⟩,last⟩,
    ⟨u,v,start,by rw [if_pos hit]; exact ⟨entryEq,exitEq,obs2⟩,finish⟩⟩
theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,StreamKill.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamKill.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,z,m,_⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · refine ⟨t,run,fun _ other => unique other run,?_⟩
    obtain ⟨u,v,first,inner,last⟩ := run
    have lim : (entry b s q).length ≤ 46 := by rw [entry,List.length_map]; exact pathBound q
    have tail : (exitPath b s).length = 3 := rfl
    by_cases hit : matched q
    · rw [if_pos hit] at inner
      obtain ⟨v',run',_,records,obs,cost⟩ := StreamKill.ARM64.equal.termination (b-4480) u q.kill inner.1
      cases StreamKill.ARM64.unique inner.2 run'
      refine ⟨⟨StreamKill.ARM64.entry (b-4480) u q.kill,records,StreamKill.ARM64.exitPath (b-4480) u⟩,
        ⟨u,v,first,by rw [if_pos hit]; exact ⟨rfl,rfl,obs⟩,last⟩,?_⟩
      unfold Trace.cost
      dsimp only
      omega
    rw [if_neg hit] at inner
    refine ⟨⟨[],[],[]⟩,⟨u,v,first,by rw [if_neg hit]; exact ⟨inner,rfl⟩,last⟩,?_⟩
    simp only [Trace.cost,List.length_nil,List.map_nil,List.sum_nil]
    omega
  · exact ⟨t,run,z,m⟩

end Libp2p.QuicStreamReset.ARM64
