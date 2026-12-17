import Proofs.OnAcceptedX86_64Timing
import Proofs.OnAcceptedX86_64Bound
namespace Libp2p.OnAccepted.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


variable {z : Request} {x y v w : Cpu}

theorem sameOffset (pub : Public s t q z) : offset q = offset z := by
  simp only [offset,ConnNew.offset,ConnNew.rx,pub.heap,pub.transport,pub.selection]
  split <;> rename_i h <;> simp only [h,if_true,if_false]

theorem sameRoute (pub : Public s t q z) : route q = route z := by
  simp only [route,sameOffset pub,room,pub.count,pub.size]
  by_cases z0 : offset z = 0
  · by_cases f : z.size - (24 + z.count) < 24 <;> simp only [z0,f,if_true,if_false]
  · by_cases f : z.size - (24 + z.count) < 32 <;> simp only [z0,f,if_true,if_false]

theorem sameReport {k : Block} (pub : Public s t q z)
    (h : Piece r b s q x y k) (g : Piece r b t z v w k) :
    report b s q x k = report b t z v k := by
  have fr : frame s = frame t := by rw [frame,frame,pub.stack]
  have lk : link s = link t := by rw [link,link,fr]
  cases k with
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,row,cursor,pub.state,pub.input,fr,pub.actions,pub.time,pub.count,
        sameOffset pub,lk,pub.stack]
    simp only [report,eq]
  | allocate =>
    obtain ⟨⟨p,outX⟩,entry,_⟩ := h
    obtain ⟨⟨p',outV⟩,entry',_⟩ := g
    have f : ConnNew.X86_64.PublicTraceClaim := ConnNew.X86_64.equal.publicTrace
    obtain ⟨_,_,_,_,st,look,hp⟩ := f r _ _ _ _ _ entry entry'
      pub.layout pub.selection pub.transport pub.heap
      (p.state.trans (pub.state.trans p'.state.symm))
      (p.input.trans ((congrArg (·+32) fr).trans p'.input.symm))
      (outX.trans ((congrArg (·+48) fr).trans outV.symm))
      (p.sp.trans (lk.trans p'.sp.symm))
    have need : ConnNew.needsHeap q.allocation ↔ ConnNew.needsHeap z.allocation := by
      simp only [ConnNew.needsHeap,pub.selection,pub.transport]
    simp only [report,st,look,hp]
    by_cases req : ConnNew.needsHeap q.allocation
    · rw [if_pos req,if_pos (need.mp req)]
    · rw [if_neg req,if_neg (mt need.mpr req)]
  | free =>
    obtain ⟨ac,p,entry,_⟩ := h
    obtain ⟨_,p',entry',_⟩ := g
    have same := pub.rollback ac
    rw [same] at entry
    have f : ConnFree.X86_64.PublicTraceClaim := ConnFree.X86_64.equal.publicTrace
    obtain ⟨_,_,_,_,eq⟩ := f r _ _ _ _ entry entry'
      (p.state.trans (pub.state.trans p'.state.symm))
      (p.input.trans ((congrArg (·+48) fr).trans p'.input.symm))
      (p.sp.trans (lk.trans p'.sp.symm))
    simp only [report,same,eq]

theorem sameChain {ks : List Block} (pub : Public s t q z)
    (h : Chain r b s q x y ks) (g : Chain r b t z v w ks) :
    ∃ records, Observed r b s q x y ks records ∧ Observed r b t z v w ks records := by
  induction ks generalizing x v with
  | nil => exact ⟨[],⟨h,rfl⟩,g,rfl⟩
  | cons k ks ih =>
    obtain ⟨a,step,rest⟩ := h
    obtain ⟨a',step',rest'⟩ := g
    obtain ⟨records,l,r'⟩ := ih rest rest'
    exact ⟨_,⟨a,records,step,rfl,l⟩,a',records,step',congrArg (· :: records) (sameReport pub step step'),r'⟩

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q z e f pub
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  have l := left
  unfold Run at l
  rw [sameRoute pub] at l
  obtain ⟨records,u,v⟩ := sameChain pub l right
  rw [←sameRoute pub] at u
  exact ⟨x,y,records,left,right,u,v⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,ConnNew.X86_64.equal,ConnFree.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  have ref : ReferenceClaim := by
    intro r b s q e
    obtain ⟨_,run,_,m,_⟩ := verified e
    exact ⟨_,run,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    ConnNew.X86_64.equal.timing,ConnFree.X86_64.equal.timing,publicTrace⟩,effects⟩
  · intro r b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro r b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.OnAccepted.X86_64
