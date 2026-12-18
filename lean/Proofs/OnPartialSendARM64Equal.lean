import Proofs.OnPartialSendARM64Timing
import Proofs.OnPartialSendARM64Bound
namespace Libp2p.OnPartialSend.ARM64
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
  simp only [route,validate,checked,negotiatedPath,eligible,searched,subscribedPath,fallback,launch,finish,pub.range,pub.status,
    pub.matchTopic,pub.enable,pub.capability,pub.nonempty,pub.requests,pub.optional]

theorem sameReport {k : Block} (pub : Public s t q z)
    (h : Piece b s q x y k) (g : Piece b t z v w k) :
    report b s q x k = report b t z v k := by
  have fr : frame s = frame t := by rw [frame,frame,pub.stack]
  cases k with
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      have addr := pub.address
      have slot := pub.slot
      have eq : includeMessage q ↔ includeMessage z := by
        simp only [includeMessage,ne_eq,pub.nonempty,pub.matchTopic,pub.requests]
      have desc : descriptor (arg t) q = descriptor (arg t) z := by
        simp only [descriptor,eq]
      rw [pub.state] at addr slot
      simp only [event,addr,slot,desc,pub.state,pub.input,fr]
    simp only [report,eq]
  | find =>
    obtain ⟨p,i,o,d,entry,_⟩ := h
    obtain ⟨p',i',o',d',entry',_⟩ := g
    have f : TopicFind.ARM64.PublicTraceClaim := TopicFind.ARM64.equal.publicTrace
    obtain ⟨_,_,_,_,eq⟩ := f _ _ _ _ _ entry entry' pub.lookup
      (p.trans (pub.state.trans p'.symm)) (i.trans (pub.input.trans i'.symm))
      (o.trans ((congrArg (·+48) fr).trans o'.symm))
    simp only [report,eq]
  | transmit f =>
    obtain ⟨sel,p,o,_⟩ := h
    obtain ⟨_,p',o',_⟩ := g
    have same := pub.request f sel
    have eq := GSSendPartial.ARM64.traceEq (b+27184) (packet z f) (s:=x) (t:=v)
      (p.state.trans (pub.state.trans p'.state.symm))
      (p.input.trans ((congrArg (· + offset f) pub.input).trans p'.input.symm))
      (p.sp.trans (fr.trans p'.sp.symm))
      (o.trans (pub.payload.trans o'.symm))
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
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,TopicFind.ARM64.equal,GSSendPartial.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,status,m,_⟩ := verified e
    exact ⟨_,run,abi,status,m⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨_,run,_,status,m,_⟩ := verified e
    exact ⟨_,run,status,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    TopicFind.ARM64.equal.timing,GSSendPartial.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.OnPartialSend.ARM64
