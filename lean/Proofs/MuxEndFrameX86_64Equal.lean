import Requirements.MuxEndFrameX86_64Equal
import Proofs.MuxEndFrameX86_64Verify
namespace Libp2p.MuxEndFrame.X86_64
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
  obtain ⟨x,y,i,m,f⟩ := a
  obtain ⟨z,w,j,n,g⟩ := d
  cases segment_unique i j rfl
  have same : y = w := by
    by_cases h : matched q
    · rw [if_pos h] at m n
      exact StreamKill.X86_64.unique m.2 n.2
    rw [if_neg h] at m n
    by_cases hf : finish q
    · rw [if_pos hf] at m n
      exact StreamRemoteFin.X86_64.segment_unique m.2 n.2 rfl
    rw [if_neg hf] at m n
    exact m.symm.trans n
  cases same
  exact segment_unique f g rfl

theorem pathBound (q : Request) : (path q).length ≤ 46 := by
  unfold path
  repeat' split
  all_goals decide

theorem atCall (hit : matched q) (e : Boundary r b s q) (part : Segment r b s (entry b s q) t) :
    ptr t = ptr s ∧ arg t = arg s ∧ actions t = actions s ∧ t.regs.rsp = frame s := by
  obtain ⟨loc,tr,ok,_,_,p,a,d,sp,_⟩ := check e
  have h := loc.run e.code (tr.symm ▸ ok)
  rw [tr] at h
  cases segment_unique h part rfl
  have nf : ¬finish q := fun h => hit.2 h.2.1
  rw [if_neg nf] at p a d
  exact ⟨p,a,d,by rw [if_pos (Or.inl hit : matched q ∨ finish q)] at sp; exact sp⟩

theorem atFin (hit : finish q) (e : Boundary r b s q) (part : Segment r b s (entry b s q) t) :
    ptr t = slot (ptr s) q ∧ arg t = actions s ∧ actions t = arg s+160 ∧ t.regs.rsp = frame s := by
  obtain ⟨loc,tr,ok,_,_,p,a,d,sp,_⟩ := check e
  have h := loc.run e.code (tr.symm ▸ ok)
  rw [tr] at h
  cases segment_unique h part rfl
  rw [if_pos hit] at p a d
  exact ⟨p,a,d,by rw [if_pos (Or.inr hit : matched q ∨ finish q)] at sp; exact sp⟩

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et p a sp act
  obtain ⟨x,left,_⟩ := verified es
  obtain ⟨y,right,_⟩ := verified et
  have ent : entry b s q = entry b t q := by
    apply List.map_congr_left
    intro k _
    simp [event,conn,frame,ptr,arg,actions,p,a,sp,act]
  have done : exitPath b s = exitPath b t := by simp only [exitPath,frame,sp]
  obtain ⟨m,n,first,l,last⟩ := left
  obtain ⟨u,v,start,g,tailRun⟩ := right
  have firstRun : Run r b s x q := ⟨m,n,first,l,last⟩
  have secondRun : Run r b t y q := ⟨u,v,start,g,tailRun⟩
  by_cases hit : matched q
  case neg =>
    rw [if_neg hit] at l g
    by_cases hf : finish q
    · rw [if_pos hf] at l g
      obtain ⟨p1,a1,d1,sp1⟩ := atFin hf es first
      obtain ⟨p2,a2,d2,sp2⟩ := atFin hf et start
      have slots : slot (ptr s) q = slot (ptr t) q := by simp only [slot,ptr,p]
      have args : arg s+160 = arg t+160 := by simp only [arg,a]
      obtain ⟨_,_,_,_,same⟩ := StreamRemoteFin.X86_64.publicTrace r (b-77168) m u q.fin l.1 g.1
        (p1.trans (slots.trans p2.symm)) (a1.trans (act.trans a2.symm))
        (d1.trans (args.trans d2.symm))
        (sp1.trans ((show frame s = frame t by unfold frame; rw [sp]).trans sp2.symm))
      exact ⟨x,y,⟨StreamRemoteFin.X86_64.events (b-77168) m q.fin,[],[]⟩,firstRun,secondRun,ent,done,
        ⟨m,n,first,by rw [if_neg hit,if_pos hf]; exact ⟨l.2,rfl⟩,last⟩,
        ⟨u,v,start,by rw [if_neg hit,if_pos hf]; exact ⟨g.2,by rw [same]⟩,tailRun⟩⟩
    rw [if_neg hf] at l g
    exact ⟨x,y,⟨[],[],[]⟩,firstRun,secondRun,ent,done,
      ⟨m,n,first,by rw [if_neg hit,if_neg hf]; exact ⟨l,rfl⟩,last⟩,
      ⟨u,v,start,by rw [if_neg hit,if_neg hf]; exact ⟨g,rfl⟩,tailRun⟩⟩
  rw [if_pos hit] at l g
  obtain ⟨p1,a1,d1,sp1⟩ := atCall hit es first
  obtain ⟨p2,a2,d2,sp2⟩ := atCall hit et start
  obtain ⟨w,z,records,rw1,rw2,entryEq,exitEq,obs1,obs2⟩ := StreamKill.X86_64.publicTrace r (b-4656) m u q.kill l.1 g.1
    (p1.trans (p.trans p2.symm)) (a1.trans (a.trans a2.symm))
    (sp1.trans ((show frame s = frame t by unfold frame; rw [sp]).trans sp2.symm))
    (d1.trans (act.trans d2.symm))
  cases StreamKill.X86_64.unique l.2 rw1
  cases StreamKill.X86_64.unique g.2 rw2
  exact ⟨x,y,⟨StreamKill.X86_64.entry (b-4656) m q.kill,records,StreamKill.X86_64.exitPath (b-4656) m⟩,
    firstRun,secondRun,ent,done,
    ⟨m,n,first,by rw [if_pos hit]; exact ⟨rfl,rfl,obs1⟩,last⟩,
    ⟨u,v,start,by rw [if_pos hit]; exact ⟨entryEq,exitEq,obs2⟩,tailRun⟩⟩
theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,StreamKill.X86_64.equal,StreamRemoteFin.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,StreamKill.X86_64.equal.timing,StreamRemoteFin.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,z,m,_⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · refine ⟨t,run,fun _ other => unique other run,?_⟩
    obtain ⟨u,v,first,inner,last⟩ := run
    have lim : (entry b s q).length ≤ 46 := by rw [entry,List.length_map]; exact pathBound q
    have back : (resume b q).length ≤ 1 := by unfold resume; split <;> simp
    have tail : (exitPath b s).length = 3 := rfl
    by_cases hit : matched q
    · rw [if_pos hit] at inner
      obtain ⟨v',run',_,records,obs,cost⟩ := StreamKill.X86_64.equal.termination r (b-4656) u q.kill inner.1
      cases StreamKill.X86_64.unique inner.2 run'
      refine ⟨⟨StreamKill.X86_64.entry (b-4656) u q.kill,records,StreamKill.X86_64.exitPath (b-4656) u⟩,
        ⟨u,v,first,by rw [if_pos hit]; exact ⟨rfl,rfl,obs⟩,last⟩,?_⟩
      unfold Trace.cost
      dsimp only
      omega
    rw [if_neg hit] at inner
    by_cases hf : finish q
    · rw [if_pos hf] at inner
      obtain ⟨_,_,bound,_⟩ := StreamRemoteFin.X86_64.equal.termination r (b-77168) u q.fin inner.1
      refine ⟨⟨StreamRemoteFin.X86_64.events (b-77168) u q.fin,[],[]⟩,
        ⟨u,v,first,by rw [if_neg hit,if_pos hf]; exact ⟨inner.2,rfl⟩,last⟩,?_⟩
      simp only [Trace.cost,List.length_nil,List.map_nil,List.sum_nil]
      omega
    rw [if_neg hf] at inner
    refine ⟨⟨[],[],[]⟩,⟨u,v,first,by rw [if_neg hit,if_neg hf]; exact ⟨inner,rfl⟩,last⟩,?_⟩
    simp only [Trace.cost,List.length_nil,List.map_nil,List.sum_nil]
    omega
  · exact ⟨t,run,z,m⟩

end Libp2p.MuxEndFrame.X86_64
