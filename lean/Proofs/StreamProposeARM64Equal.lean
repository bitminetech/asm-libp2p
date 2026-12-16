import Proofs.StreamProposeARM64Finish
namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem unique (h : Run b s t q) (g : Run b s u q) : t = u := by
  unfold Run at h g
  split at h
  · rename_i side
    rw [if_pos side] at g
    obtain ⟨x,y,z,w,p,c,d,f,l⟩ := h
    obtain ⟨x',y',z',w',p',c',d',f',l'⟩ := g
    cases segment_unique p p' rfl
    cases selectorUnique c c'
    cases segment_unique d d' rfl
    cases StreamMsOut.ARM64.unique f f'
    exact segment_unique l l' rfl
  · rename_i side
    rw [if_neg side] at g
    obtain ⟨z,w,p,c,l⟩ := h
    obtain ⟨z',w',p',c',l'⟩ := g
    cases segment_unique p p' rfl
    cases StreamMsProto.ARM64.unique c c'
    exact segment_unique l l' rfl

theorem gossipDetails (e : CallBoundary b s q) (side : q.proposals = 0) {x y z w : State}
    (h : GPath b s x y z w t q) : SelectArgs b s x q ∧ GossipArgs b s z q := by
  obtain ⟨_,p,fx,fp,hx⟩ := first e side
  cases segment_unique p h.1 rfl
  obtain ⟨_,c,hy⟩ := encoder e side fx fp hx
  cases selectorUnique c h.2.1
  obtain ⟨_,d,_,_,hz⟩ := middle e hy
  cases segment_unique d h.2.2.1 rfl
  exact ⟨hx,hz⟩

theorem appDetails (e : CallBoundary b s q) (side : q.proposals ≠ 0) {z w : State}
    (h : APath b s z w t q) : AppArgs b s z q := by
  obtain ⟨_,p,_,_,hz⟩ := appFirst e side
  cases segment_unique p h.1 rfl
  exact hz

theorem correct (v : Valid q) : Correct q := by
  unfold Correct
  split
  · exact StreamMsOut.correct (v.gossip ‹_›).2
  · exact StreamMsProto.correct (v.app ‹_›).1

theorem bound (e : CallBoundary b s q) : Bounded b s t q := by
  unfold Bounded
  split
  · rename_i side
    intro x y z w p i j l m h
    have v := (e.valid.gossip side).2
    have n := StreamMsOut.ARM64.bound (e.gossip side z (gossipDetails e side p).2) i j l m h
    have len := (StreamMsOut.correct v).2.1
    have size : q.gossip.bytes.length ≤ 134 := v.slice.size
    have c : (GsProposal.ARM64.callTrace (b+928) x).length = 14 := rfl
    simp only [firstTrace,middleTrace,resumeTrace,c,List.length_cons,List.length_nil]
    omega
  · rename_i side
    intro z w p i j l m h
    have v := (e.valid.app side).1
    have n := StreamMsProto.ARM64.bound (e.app side z (appDetails e side p)) i j l m h
    have len := (StreamMsProto.correct v).2.1
    have size : q.app.bytes.length ≤ 128 := v.slice.size
    simp only [appTrace,endTrace,List.length_cons,List.length_nil]
    omega

theorem tracePublic : PublicTraceClaim := by
  intro b s t q bytes es v len et state key stack
  obtain ⟨sf,h,_⟩ := verified es
  obtain ⟨tf,g,_⟩ := verified et
  have fr : frame s = frame t := by simp only [frame,stack]

  change ptr s = ptr t at state
  change arg s = arg t at key
  unfold Run at h g
  unfold SameTrace
  split
  · rename_i side
    have side' : v.proposals = 0 := side
    rw [if_pos side] at h
    rw [if_pos side'] at g
    obtain ⟨x,y,z,u,p⟩ := h
    obtain ⟨x',y',z',u',p'⟩ := g
    obtain ⟨hx,hz⟩ := gossipDetails es side p
    obtain ⟨hx',hz'⟩ := gossipDetails et side' p'
    obtain ⟨va,vb,vi⟩ := inputWords es side hx
    obtain ⟨va',vb',vi'⟩ := inputWords et side' hx'
    have ex := es.select side x hx
    have ex' := et.select side' x' hx'
    have ez := es.gossip side z hz
    have ez' := et.gossip side' z' hz'
    obtain ⟨_,_,sp,_,a,d,f,_⟩ := hx
    obtain ⟨_,_,sp',_,a',d',f',_⟩ := hx'
    obtain ⟨_,_,_,_,gs⟩ := (show GsProposal.ARM64.PublicTraceClaim from GsProposal.ARM64.equal.publicTrace)
      _ _ _ ex ex'
      (a.trans (by rw [state]; exact a'.symm)) (d.trans (by rw [state]; exact d'.symm))
      (f.trans (by rw [fr]; exact f'.symm))
      (va.trans va'.symm) (vb.trans vb'.symm) (vi.trans vi'.symm)
    obtain ⟨_,_,sz,_,a,d,f,_⟩ := hz
    obtain ⟨_,_,sz',_,a',d',f',_⟩ := hz'
    obtain ⟨i,j,l,m,w,i',j',l',m',w',pa,pb,eq⟩ := StreamMsOut.ARM64.tracePublic _ _ _ _ v.gossip.bytes
      ez rfl (f.trans (by rw [fr]; exact f'.symm)) ez'
      (a.trans (state.trans a'.symm)) (d.trans (by rw [fr]; exact d'.symm)) (sz.trans ((fr).trans sz'.symm))
    have eu := StreamMsOut.ARM64.unique (show StreamMsOut.ARM64.Run _ _ _ _ from ⟨i,j,l,m,pa⟩) p.2.2.2.1
    have eu' := StreamMsOut.ARM64.unique (show StreamMsOut.ARM64.Run _ _ _ _ from ⟨i',j',l',m',pb⟩) p'.2.2.2.1
    subst w w'
    refine ⟨?_,x,y,z,u,sf,x',y',z',u',tf,p,p',gs,i,j,l,m,i',j',l',m',pa,pb,eq⟩
    simp only [firstTrace,middleTrace,resumeTrace,fr,state,key,stack,v]
  · rename_i side
    have side' : v.proposals ≠ 0 := side
    rw [if_neg side] at h
    rw [if_neg side'] at g
    obtain ⟨z,u,p⟩ := h
    obtain ⟨z',u',p'⟩ := g
    have hz := appDetails es side p
    have hz' := appDetails et side' p'
    have ez := es.app side z hz
    have ez' := et.app side' z' hz'
    obtain ⟨_,_,sz,_,a,d,_⟩ := hz
    obtain ⟨_,_,sz',_,a',d',_⟩ := hz'
    obtain ⟨i,j,l,m,w,i',j',l',m',w',pa,pb,eq⟩ := StreamMsProto.ARM64.tracePublic _ _ _ _ bytes
      ez len ez' (a.trans (state.trans a'.symm))
      (d.trans (by rw [fr]; exact d'.symm)) (sz.trans ((fr).trans sz'.symm))
    have eu := StreamMsProto.ARM64.unique (show StreamMsProto.ARM64.Run _ _ _ _ from ⟨i,j,l,m,pa⟩) p.2.1
    have eu' := StreamMsProto.ARM64.unique (show StreamMsProto.ARM64.Run _ _ _ _ from ⟨i',j',l',m',pb⟩) p'.2.1
    subst w w'
    refine ⟨?_,z,u,sf,z',u',tf,p,p',i,j,l,m,i',j',l',m',pa,pb,eq⟩
    simp only [appTrace,endTrace,fr,state,key,stack,v]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,GsProposal.ARM64.equal.timing,StreamMsOut.ARM64.equal.timing,StreamMsProto.ARM64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,correct e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound (t:=t) e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩
end Libp2p.StreamPropose.ARM64
