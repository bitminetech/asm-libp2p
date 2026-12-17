import Proofs.McPutX86_64Timing
import Proofs.McPutX86_64Bound
namespace Libp2p.McPut.X86_64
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

theorem sameRoute (pub : Public s t q z) : route q = route z := by
  have a : full q ↔ full z := by simp only [full,pub.used,pub.capacity]
  have b : wraps q ↔ wraps z := by simp only [wraps,pub.head,pub.capacity]
  by_cases f : full z <;> by_cases w : wraps z <;> simp [route,push,finish,a,b,f,w]

theorem sameReport {k : Block} (pub : Public s t q z)
    (h : Piece r b s q x y k) (g : Piece r b t z v w k) :
    report b s q x k = report b t z v k := by
  have fr : frame s = frame t := by rw [frame,frame,pub.stack]
  have lk : link s = link t := by rw [link,link,fr]
  cases k with
  | reset =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,cursor,row,pub.state,pub.input,fr,position,stride,pub.tx,pub.head,pub.entries,lk,pub.stack]
    have same : loopTrace b s q = loopTrace b t z := by
      funext n
      simp only [loopTrace,cursor,row,position,stride,pub.tx,pub.entries,pub.head,pub.state,eq]
    simp only [report,clearedTrace,pub.tx,same]
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,cursor,row,pub.state,pub.input,fr,position,stride,pub.tx,pub.head,pub.entries,lk,pub.stack]
    simp only [report,eq]
  | add =>
    have px := h.1
    have pv := g.1
    have a1 := px.state
    have a2 := pv.state
    have b1 := px.input
    have b2 := pv.input
    simp only [indexBase,pub.index,pub.state,pub.input] at a1 a2 b1 b2
    simp only [ptr,arg] at a1 a2 b1 b2
    simp only [report,IdxAdd.X86_64.events,pub.probe,pub.cells,a1,a2,b1,b2,px.sp,pv.sp,lk]
  | remove =>
    have p := h.2.1
    have d := g.2.1
    have ax := p.state.trans pub.state
    have ay := p.input.trans (congrArg (· + 32) pub.input)
    have as' := p.sp.trans lk
    simp only [report,McDropTail.X86_64.events,McDropTail.X86_64.firstTrace,McDropTail.X86_64.lastTrace,McDropTail.X86_64.emptyTrace,McDropTail.X86_64.middleTrace,McDropTail.X86_64.frame,McDropTail.X86_64.freeTrace,McDropTail.X86_64.delTrace,McDropTail.X86_64.ptr,McDropTail.X86_64.arg,McDropTail.X86_64.slot,pub.eviction h.1,ax,ay,d.state,d.input,as',d.sp]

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
    exact ⟨_,run,foot,IdxAdd.X86_64.equal,McDropTail.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  have ref : ReferenceClaim := by
    intro r b s q e
    obtain ⟨_,run,_,m,_⟩ := verified e
    exact ⟨_,run,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    IdxAdd.X86_64.equal.timing,McDropTail.X86_64.equal.timing,publicTrace⟩,effects⟩
  · intro r b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro r b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.McPut.X86_64
