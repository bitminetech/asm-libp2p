import Proofs.SeenAddARM64Timing
import Proofs.SeenAddARM64Bound
namespace Libp2p.SeenAdd.ARM64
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
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,row,pub.state,pub.input,fr,pub.output,pub.head,pub.entries]
    simp only [report,eq]
  | add =>
    have px := h.1
    have pv := g.1
    have a1 := px.state
    have a2 := pv.state
    have b1 := px.input
    have b2 := pv.input
    simp only [indexBase,pub.index,pub.state,pub.input] at a1 a2 b1 b2
    simp only [ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg] at a1 a2 b1 b2
    simp only [report,IdxAdd.ARM64.events,pub.probe,pub.cells,a1,a2,b1,b2]
  | remove =>
    obtain ⟨px,o1,k1⟩ := h.2.1
    obtain ⟨pv,o2,k2⟩ := g.2.1
    have a1 := px.state
    have a2 := pv.state
    have b1 := px.input
    have b2 := pv.input
    have hp := pub.state
    have hy := pub.input
    simp only [ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg] at hp hy
    simp only [indexBase,table,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,pub.index,hp,hy,pub.entries] at a1 a2 b1 b2 o1 o2 k1 k2
    simp only [report,SeenDropTail.ARM64.events,SeenDropTail.ARM64.prologue,IdxDel.ARM64.events,
      SeenDropTail.ARM64.count,IdxDel.ARM64.ptr,IdxDel.ARM64.arg,IdxDel.ARM64.input,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,pub.eviction h.1,a1,a2,b1,b2,o1,o2,k1,k2]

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
    exact ⟨_,run,foot,IdxAdd.ARM64.equal,SeenDropTail.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨_,run,_,m,_⟩ := verified e
    exact ⟨_,run,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    IdxAdd.ARM64.equal.timing,SeenDropTail.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.SeenAdd.ARM64
