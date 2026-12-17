import Proofs.OnAcceptedARM64Timing
import Proofs.OnAcceptedARM64Bound
namespace Libp2p.OnAccepted.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

variable {z : Request} {x y v w : State}

theorem sameOffset (pub : Public s t q z) : offset q = offset z := by
  simp only [offset,ConnNew.offset,ConnNew.rx,pub.heap,pub.transport,pub.selection]
  split <;> rename_i h <;> simp only [h,if_true,if_false]

theorem sameRoute (pub : Public s t q z) : route q = route z := by
  simp only [route,sameOffset pub,room,pub.count,pub.size]
  by_cases z0 : offset z = 0
  · by_cases f : z.size - (24 + z.count) < 24 <;> simp only [z0,f,if_true,if_false]
  · by_cases f : z.size - (24 + z.count) < 32 <;> simp only [z0,f,if_true,if_false]

theorem sameReport {k : Block} (pub : Public s t q z)
    (h : Piece b s q x y k) (g : Piece b t z v w k) :
    report b s q x k = report b t z v k := by
  have fr : frame s = frame t := by rw [frame,frame,pub.stack]
  cases k with
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,row,cursor,pub.state,pub.input,fr,pub.actions,pub.time,pub.count,
        sameOffset pub]
    simp only [report,eq]
  | allocate =>
    obtain ⟨⟨p,outX⟩,entry,_⟩ := h
    obtain ⟨⟨p',outV⟩,entry',_⟩ := g
    have f : ConnNew.ARM64.PublicTraceClaim := ConnNew.ARM64.equal.publicTrace
    obtain ⟨_,_,_,_,st,look,hp⟩ := f _ _ _ _ _ entry entry'
      pub.layout pub.selection pub.transport pub.heap
      (p.state.trans (pub.state.trans p'.state.symm))
      (p.input.trans ((congrArg (·+40) fr).trans p'.input.symm))
      (outX.trans ((congrArg (·+56) fr).trans outV.symm))
      (p.sp.trans (fr.trans p'.sp.symm))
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
    have f : ConnFree.ARM64.PublicTraceClaim := ConnFree.ARM64.equal.publicTrace
    obtain ⟨_,_,_,_,eq⟩ := f _ _ _ _ entry entry'
      (p.state.trans (pub.state.trans p'.state.symm))
      (p.input.trans ((congrArg (·+56) fr).trans p'.input.symm))
      (p.sp.trans (fr.trans p'.sp.symm))
    simp only [report,same,eq]

theorem sameChain {ks : List Block} (pub : Public s t q z)
    (h : Chain b s q x y ks) (g : Chain b t z v w ks) :
    ∃ records, Observed b s q x y ks records ∧ Observed b t z v w ks records := by
  induction ks generalizing x v with
  | nil => exact ⟨[],⟨h,rfl⟩,g,rfl⟩
  | cons k ks ih =>
    obtain ⟨a,step,rest⟩ := h
    obtain ⟨a',step',rest'⟩ := g
    obtain ⟨records,l,r'⟩ := ih rest rest'
    exact ⟨_,⟨a,records,step,rfl,l⟩,a',records,step',congrArg (· :: records) (sameReport pub step step'),r'⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q z e f pub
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
    intro b s q e
    obtain ⟨_,run,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,ConnNew.ARM64.equal,ConnFree.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨_,run,_,m,_⟩ := verified e
    exact ⟨_,run,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    ConnNew.ARM64.equal.timing,ConnFree.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.OnAccepted.ARM64
