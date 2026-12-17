import Proofs.McPutARM64Timing
import Proofs.McPutARM64Bound
namespace Libp2p.McPut.ARM64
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
  have a : full q ↔ full z := by simp only [full,pub.used,pub.capacity]
  have b : wraps q ↔ wraps z := by simp only [wraps,pub.head,pub.capacity]
  by_cases f : full z <;> by_cases w : wraps z <;> simp [route,push,finish,a,b,f,w]

theorem sameReport {k : Block} (pub : Public s t q z)
    (h : Piece b s q x y k) (g : Piece b t z v w k) :
    report b s q x k = report b t z v k := by
  have fr : frame s = frame t := by rw [frame,frame,pub.stack]
  cases k with
  | reset =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,cursor,row,pub.state,pub.input,fr,position,stride,pub.tx,pub.head,pub.entries]
    have same : loopTrace b s q = loopTrace b t z := by
      funext n
      simp only [loopTrace,cursor,row,position,stride,pub.tx,pub.entries,pub.head,pub.state,eq]
    simp only [report,clearedTrace,pub.tx,same]
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,cursor,row,pub.state,pub.input,fr,position,stride,pub.tx,pub.head,pub.entries]
    simp only [report,eq]
  | add =>
    have px := h.1
    have pv := g.1
    have a1 := px.state
    have a2 := pv.state
    have b1 := px.input
    have b2 := pv.input
    simp only [indexBase,pub.index,pub.state,pub.input] at a1 a2 b1 b2
    simp only [ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg] at a1 a2 b1 b2
    simp only [report,IdxAdd.ARM64.events,pub.probe,pub.cells,a1,a2,b1,b2]
  | remove =>
    have p := h.2.1
    have d := g.2.1
    have ax := p.state.trans pub.state
    have ay := p.input.trans (congrArg (· + 32) pub.input)
    have as' := p.sp.trans fr
    simp only [report,McDropTail.ARM64.events,McDropTail.ARM64.firstTrace,McDropTail.ARM64.lastTrace,McDropTail.ARM64.emptyTrace,McDropTail.ARM64.middleTrace,McDropTail.ARM64.frame,McDropTail.ARM64.freeTrace,McDropTail.ARM64.delTrace,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,McDropTail.ARM64.startTrace,pub.eviction h.1,ax,ay,d.state,d.input,as',d.sp]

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
    exact ⟨_,run,foot,IdxAdd.ARM64.equal,McDropTail.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨_,run,_,m,_⟩ := verified e
    exact ⟨_,run,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    IdxAdd.ARM64.equal.timing,McDropTail.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.McPut.ARM64
