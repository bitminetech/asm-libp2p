import Proofs.YamuxStreamARM64Timing
import Proofs.YamuxStreamARM64Bound
namespace Libp2p.YamuxStream.ARM64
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
  have result := pub.result
  rw [pub.side] at result
  simp only [route,ordinary,incoming,uniqueSyn,admitted,opened,pub.side,result,pub.parity,pub.full,pub.slot]

theorem sameReport {k : Block} (pub : Public s t q z)
    (h : Piece b s q x y k) (g : Piece b t z v w k) :
    report b s q x k = report b t z v k := by
  have fr : frame s = frame t := by rw [frame,frame,pub.stack]
  cases k with
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,pub.state,pub.input,pub.output,pub.slot,pub.owner,fr]
    simp only [report,eq]
  | find side =>
    obtain ⟨p,i,o,d,entry,_⟩ := h
    obtain ⟨p',i',o',d',entry',_⟩ := g
    have f : MuxFind.ARM64.PublicTraceClaim := MuxFind.ARM64.equal.publicTrace
    obtain ⟨_,_,_,_,eq⟩ := f _ _ _ _ _ entry entry' (pub.find side)
      (p.trans (pub.state.trans p'.symm))
      (i.trans ((congrArg (·+40) fr).trans i'.symm))
      (o.trans (pub.output.trans o'.symm))
    simp only [report,eq]
  | create =>
    obtain ⟨p,i,o,d,entry,_⟩ := h
    obtain ⟨p',i',o',d',entry',_⟩ := g
    have f : StreamNew.ARM64.PublicTraceClaim := StreamNew.ARM64.equal.publicTrace
    obtain ⟨_,_,_,_,eq,eq'⟩ := f _ _ _ _ _ entry entry' pub.layout pub.slot pub.owner pub.head
      (p.trans (pub.state.trans p'.symm)) (i.trans ((congrArg (·+40) fr).trans i'.symm))
      (o.trans (pub.output.trans o'.symm)) (d.trans (fr.trans d'.symm))
    simp only [report,eq,eq']
  | reset =>
    obtain ⟨p,i,d,entry,_⟩ := h
    obtain ⟨p',i',d',entry',_⟩ := g
    have f : MuxRst.ARM64.PublicTraceClaim := MuxRst.ARM64.equal.publicTrace
    have ep : ptr x = ptr v := by rw [p,p',pub.state,pub.owner]
    have ei : arg x = arg v := by rw [i,i',fr]
    rw [pub.reset] at entry
    obtain ⟨_,_,_,_,eq⟩ := f _ _ _ _ _ _ entry entry' ep ei
    simp only [report,pub.reset,eq]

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
    obtain ⟨_,run,_,_,foot,_⟩ := verified e
    exact ⟨_,run,foot,MuxFind.ARM64.equal,StreamNew.ARM64.equal,MuxRst.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,_,m⟩ := verified e
    exact ⟨_,run,abi,m⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨_,run,_,z,_,m⟩ := verified e
    exact ⟨_,run,z,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    MuxFind.ARM64.equal.timing,StreamNew.ARM64.equal.timing,MuxRst.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.YamuxStream.ARM64
