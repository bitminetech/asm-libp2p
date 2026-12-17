import Requirements.StreamKillX86_64Equal
import Proofs.StreamKillX86_64Verify
namespace Libp2p.StreamKill.X86_64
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
  obtain ⟨_,_,i,_,m,f⟩ := a
  obtain ⟨_,_,j,_,n,g⟩ := d
  cases segment_unique i j rfl
  cases StreamFree.X86_64.chainUnique m n
  exact segment_unique f g rfl

theorem pathBound (q : Request) : (path q).length ≤ 46 := by
  unfold path
  repeat' split
  all_goals decide

theorem atCall (e : Boundary r b s q) (part : Segment r b s (entry b s q) t) :
    ptr t = ptr s ∧ arg t = arg s ∧ t.regs.rsp = frame s := by
  obtain ⟨loc,tr,ok,_,_,p,a,sp,_⟩ := check e
  have h := loc.run e.code (tr.symm ▸ ok)
  rw [tr] at h
  cases segment_unique h part rfl
  exact ⟨p,a,sp⟩

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et p a sp act
  obtain ⟨x,left,_⟩ := verified es
  obtain ⟨y,right,_⟩ := verified et
  obtain ⟨m,n,first,cl,l,last⟩ := left
  obtain ⟨u,v,start,cr,g,finish⟩ := right
  obtain ⟨p1,a1,sp1⟩ := atCall es first
  obtain ⟨p2,a2,sp2⟩ := atCall et start
  have pub : StreamFree.X86_64.Public m u q.free q.free :=
    ⟨p1.trans (p.trans p2.symm),a1.trans (a.trans a2.symm),
      sp1.trans ((show frame s = frame t by unfold frame; rw [sp]).trans sp2.symm),
      rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨records,one,two⟩ := StreamFree.X86_64.sameChain pub l g
  refine ⟨x,y,records,⟨m,n,first,cl,l,last⟩,⟨u,v,start,cr,g,finish⟩,?_,?_,
    ⟨m,n,first,one,last⟩,⟨u,v,start,two,finish⟩⟩
  · apply List.map_congr_left
    intro k _
    simp only [event,ptr,arg,actions,frame,p,a,sp,act]
  · simp only [exitPath,frame,sp]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,StreamFree.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamFree.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,z,m,_⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · refine ⟨t,run,fun _ other => unique other run,?_⟩
    obtain ⟨u,v,first,_,inner,last⟩ := run
    obtain ⟨records,obs,cost⟩ := StreamFree.X86_64.observe inner
    refine ⟨records,⟨u,v,first,obs,last⟩,?_⟩
    simp only [entry,List.length_map,show (exitPath b s).length = 2 from rfl]
    have lim := Nat.le_trans cost (StreamFree.X86_64.routeLimit q.free)
    have := pathBound q
    unfold Request.reset
    omega
  · exact ⟨t,run,z,m⟩

end Libp2p.StreamKill.X86_64
