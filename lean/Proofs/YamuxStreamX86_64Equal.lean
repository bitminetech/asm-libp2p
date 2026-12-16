import Proofs.YamuxStreamX86_64Timing
import Proofs.YamuxStreamX86_64Bound
namespace Libp2p.YamuxStream.X86_64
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
  have result := pub.result
  rw [pub.side] at result
  simp only [route,ordinary,incoming,uniqueSyn,admitted,opened,pub.side,result,pub.parity,pub.full,pub.slot]

theorem sameReport {k : Block} (pub : Public s t q z)
    (h : Piece r b s q x y k) (g : Piece r b t z v w k) :
    report b s q x k = report b t z v k := by
  have fr : frame s = frame t := by rw [frame,frame,pub.stack]
  have lk : link s = link t := by rw [link,link,fr]
  cases k with
  | code xs =>
    have eq : event b s q = event b t z := by
      funext j
      simp only [event,pub.state,pub.input,pub.output,pub.slot,pub.owner,fr,lk,pub.stack]
    simp only [report,eq]
  | find side =>
    obtain ⟨p,i,o,d,entry,_⟩ := h
    obtain ⟨p',i',o',d',entry',_⟩ := g
    have f : MuxFind.X86_64.PublicTraceClaim := MuxFind.X86_64.equal.publicTrace
    obtain ⟨_,_,_,_,eq⟩ := f _ _ _ _ _ _ entry entry' (pub.find side)
      (p.trans (pub.state.trans p'.symm))
      (i.trans ((congrArg (·+24) fr).trans i'.symm))
      (o.trans (pub.output.trans o'.symm)) (d.trans (lk.trans d'.symm))
    simp only [report,eq]
  | create =>
    obtain ⟨p,i,o,d,entry,_⟩ := h
    obtain ⟨p',i',o',d',entry',_⟩ := g
    have f : StreamNew.X86_64.PublicTraceClaim := StreamNew.X86_64.equal.publicTrace
    obtain ⟨_,_,_,_,eq,eq'⟩ := f _ _ _ _ _ _ entry entry' pub.layout pub.slot pub.owner pub.head
      (p.trans (pub.state.trans p'.symm)) (i.trans ((congrArg (·+24) fr).trans i'.symm))
      (o.trans (pub.output.trans o'.symm)) (d.trans (lk.trans d'.symm))
    simp only [report,eq,eq']
  | reset =>
    obtain ⟨p,i,d,entry,_⟩ := h
    obtain ⟨p',i',d',entry',_⟩ := g
    have f : MuxRst.X86_64.PublicTraceClaim := MuxRst.X86_64.equal.publicTrace
    have ep : ptr x = ptr v := by rw [p,p',pub.state,pub.owner]
    have ei : arg x = arg v := by rw [i,i',fr]
    rw [pub.reset] at entry
    obtain ⟨_,_,_,_,eq⟩ := f _ _ _ _ _ _ entry entry' ep ei (d.trans (lk.trans d'.symm))
    simp only [report,pub.reset,eq]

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
    obtain ⟨_,run,_,_,foot,_⟩ := verified e
    exact ⟨_,run,foot,MuxFind.X86_64.equal,StreamNew.X86_64.equal,MuxRst.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,_,m⟩ := verified e
    exact ⟨_,run,abi,m⟩
  have ref : ReferenceClaim := by
    intro r b s q e
    obtain ⟨_,run,_,z,_,m⟩ := verified e
    exact ⟨_,run,z,m⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,⟨timing,
    MuxFind.X86_64.equal.timing,StreamNew.X86_64.equal.timing,MuxRst.X86_64.equal.timing,publicTrace⟩,effects⟩
  · intro r b s q e
    obtain ⟨_,run,abi,_⟩ := verified e
    exact ⟨_,run,abi⟩
  · intro r b s q e
    obtain ⟨_,run,_⟩ := verified e
    obtain ⟨records,observed,cost⟩ := observe run
    exact ⟨_,run,fun _ other => chainUnique other run,records,observed,Nat.le_trans cost (routeLimit q)⟩

end Libp2p.YamuxStream.X86_64
