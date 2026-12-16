import Proofs.OnPartialScoreARM64Timing
import Proofs.OnPartialScoreARM64Bound
namespace Libp2p.OnPartialScore.ARM64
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

theorem sameRoute (pub : Public s t q z) : route q = route z := by
  simp only [route,checked,searched,scored,pub.range,pub.status,pub.matchTopic,pub.verdict]

theorem sameReport {k : Block} (pub : Public s t q z)
    (h : Piece b s q x y k) (g : Piece b t z v w k) :
    report b s q x k = report b t z v k := by
  have fr : frame s = frame t := by rw [frame,frame,pub.stack]
  cases k with
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      have addr := pub.address
      rw [pub.state] at addr
      simp only [event,addr,pub.state,pub.input,fr]
    simp only [report,eq]
  | find =>
    obtain ⟨p,i,o,d,entry,_⟩ := h
    obtain ⟨p',i',o',d',entry',_⟩ := g
    have f : TopicFind.ARM64.PublicTraceClaim := TopicFind.ARM64.equal.publicTrace
    obtain ⟨_,_,_,_,eq⟩ := f _ _ _ _ _ entry entry' pub.lookup
      (p.trans (pub.state.trans p'.symm)) (i.trans (pub.input.trans i'.symm))
      (o.trans ((congrArg (·+48) fr).trans o'.symm))
    simp only [report,eq]
  | deliver =>
    obtain ⟨good,found,ac,p,i,d,entry,_⟩ := h
    obtain ⟨_,_,_,p',i',d',entry',_⟩ := g
    have same := pub.positive good found ac
    rw [same] at entry
    have f : ScoreDelivery.ARM64.PublicTraceClaim := ScoreDelivery.ARM64.equal.publicTrace
    obtain ⟨_,_,_,_,eq⟩ := f _ _ _ _ entry entry'
      (p.trans (pub.state.trans p'.symm)) (i.trans ((congrArg (·+40) fr).trans i'.symm))
    simp only [report,same,eq]
  | invalid =>
    obtain ⟨good,found,ac,p,i,d,entry,_⟩ := h
    obtain ⟨_,_,_,p',i',d',entry',_⟩ := g
    have same := pub.negative good found ac
    rw [same] at entry
    have f : ScoreInvalid.ARM64.PublicTraceClaim := ScoreInvalid.ARM64.equal.publicTrace
    obtain ⟨_,_,_,_,eq⟩ := f _ _ _ _ entry entry'
      (p.trans (pub.state.trans p'.symm)) (i.trans ((congrArg (·+40) fr).trans i'.symm))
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
    exact ⟨_,run,foot,TopicFind.ARM64.equal,ScoreDelivery.ARM64.equal,ScoreInvalid.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨_,run,_,m,_⟩ := verified e
    exact ⟨_,run,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    TopicFind.ARM64.equal.timing,ScoreDelivery.ARM64.equal.timing,ScoreInvalid.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.OnPartialScore.ARM64
