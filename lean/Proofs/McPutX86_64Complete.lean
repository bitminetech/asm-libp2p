import Proofs.McPutX86_64Nested
import Proofs.McPutX86_64Stamp
import Proofs.McPutX86_64Setup
import Proofs.McPutX86_64KeyStart
import Proofs.McPutX86_64KeyEnd
import Proofs.McPutX86_64Reload
import Proofs.McPutX86_64Wrap
import Proofs.McPutX86_64Return
import Proofs.McPutX86_64Commit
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

def Done (b : Word) (s t : Cpu) (q : Request) :=
  Preserved s t ∧ Agrees b s t q ∧ Footprint s t q

theorem conclude (e : Boundary r b s q) (d : Live s t (b+205))
    (mem : t.mem = cleared b s q q.tx) (st : ptr t = ptr s) (head : t.regs.rcx = word (nextHead q)) :
    ∃ v, Part r b s q exitPath t v ∧ Done b s v q := by
  obtain ⟨w,seg,l,m⟩ := commit e d mem st head
  have h := resultPlan e
  rw [← m] at h
  have ch := allChanges h
  obtain ⟨v,tail,abi,zero,same⟩ := restore e l ch
  refine ⟨v,seg.append tail,abi,⟨zero,same.trans m⟩,?_⟩
  unfold Footprint
  rw [same]
  exact ch

theorem install (e : Boundary r b s q) (d : Live s t (b+38)) (mem : t.mem = removed b s q) :
    ∃ v, Chain r b s q t v (push q) ∧ Done b s v q := by
  obtain ⟨x,u,part,ins,l,m⟩ := indexReturn e d mem
  obtain ⟨y,load,l1,m1,p1,a1,h1,r1⟩ := reload e l m
  obtain ⟨v1,b1,l2,m2,p2,a2,h2,r2⟩ := keyStartRun e l1 m1 (afterAdd e) p1 a1 h1 r1
  have st2 := keyStartPlan e (afterAdd e)
  obtain ⟨v2,b2,l3,m3,p3,a3,h3,r3⟩ := keyEndRun e l2 m2 st2 p2 a2 h2 r2
  have st3 := keyEndPlan e st2
  obtain ⟨v3,b3,l4,m4,p4,a4,h4,r4⟩ := stampRun e l3 m3 st3 p3 a3 h3 r3
  obtain ⟨v4,b4,l5,m5,p5,h5,r5,w5,z5⟩ := setupRun e l4 m4 p4 a4 h4 r4
  have body : Part r b s q fillPath y v4 := ((b1.append b2).append b3).append b4
  obtain ⟨v5,b5,lr,mr,pr,hr⟩ := reset e l5 m5 p5 h5 r5 w5 z5
  obtain ⟨v6,b6,l5,m5,p5,h5⟩ := checkHead e lr mr pr hr
  unfold push finish
  by_cases wrap : wraps q
  · rw [if_pos wrap] at l5 ⊢
    obtain ⟨w,wp,lw,mw,pw,hw⟩ := wrapHead e l5 m5 p5
    obtain ⟨z,ep,done⟩ := conclude e lw mw pw (by rw [hw,nextHead,if_pos wrap];rfl)
    exact ⟨z,⟨x,part,u,ins,y,load,v4,body,v5,b5,v6,b6,w,wp,z,ep,rfl⟩,done⟩
  · rw [if_neg wrap] at l5 ⊢
    obtain ⟨z,ep,done⟩ := conclude e l5 m5 p5 (by rw [h5,nextHead,if_neg wrap]; simp only [word,BitVec.ofNat_add];rfl)
    exact ⟨z,⟨x,part,u,ins,y,load,v4,body,v5,b5,v6,b6,z,ep,rfl⟩,done⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ Agrees b s t q ∧ Footprint s t q := by
  obtain ⟨x,pre,d,m,p,a⟩ := start e
  unfold Run route
  by_cases f : full q
  · rw [if_pos f] at d ⊢
    obtain ⟨y,u,part,del,l,n⟩ := dropReturn e d m f p a
    obtain ⟨z,post,done⟩ := install e l n
    exact ⟨z,⟨x,pre,y,part,u,del,post⟩,done⟩
  · rw [if_neg f] at d ⊢
    have eq : x.mem = removed b s q := by simp only [m,removed,evict,if_neg f]
    obtain ⟨z,post,done⟩ := install e d eq
    exact ⟨z,⟨x,pre,post⟩,done⟩

end Libp2p.McPut.X86_64
