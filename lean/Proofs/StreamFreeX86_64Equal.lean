import Proofs.StreamFreeX86_64Timing
import Proofs.StreamFreeX86_64Bound
namespace Libp2p.StreamFree.X86_64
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
  simp only [route,detachPath,update,finish,pub.peer,pub.successor]

theorem sameReport {k : Block} (pub : Public s t q z)
    (h : Piece r b s q x y k) (g : Piece r b t z v w k) :
    report b s q x k = report b t z v k := by
  have fr : frame s = frame t := by rw [frame,frame,pub.stack]
  cases k with
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,slot,pub.state,pub.input,fr,pub.queue,pub.previous,pub.successor,pub.connection,pub.peer,link,pub.stack]
    simp only [report,eq]
  | reset =>
    have ex := h.2.1
    rw [pub.queue] at ex
    have same := h.1.state.trans (pub.state.trans g.1.state.symm)
    have input := h.1.input.trans (pub.input.trans g.1.input.symm)
    have stack := h.1.sp.trans ((show link s = link t by rw [link,link,fr]).trans g.1.sp.symm)
    obtain ⟨_,_,_,_,tr⟩ := StreamReset.X86_64.publicTrace _ _ _ _ _ ex g.2.1 same input stack
    simp only [report,pub.queue,tr]
  | rpc | proposals =>
    have aa := h.1.state
    have ab := g.1.state
    have ba := h.1.input
    have bb := g.1.input
    have sa := h.1.sp
    have sb := g.1.sp
    simp only [ptr,arg,link,fr] at aa ab ba bb sa sb
    have state := pub.state
    have input := pub.input
    simp only [ptr,arg] at state input
    simp only [report,HeapFree.X86_64.events,aa,ab,ba,bb,sa,sb,state,input,pub.rpc,pub.proposals]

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
    exact ⟨_,run,foot,HeapFree.X86_64.equal,StreamReset.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  have ref : ReferenceClaim := by
    intro r b s q e
    obtain ⟨_,run,_,m,_⟩ := verified e
    exact ⟨_,run,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    HeapFree.X86_64.equal.timing,StreamReset.X86_64.equal.timing,publicTrace⟩,effects⟩
  · intro r b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro r b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.StreamFree.X86_64
