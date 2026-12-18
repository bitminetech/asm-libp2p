import Proofs.GossipPeerUpX86_64PathResolve
import Proofs.GossipPeerUpX86_64PathPublish
import Proofs.GossipPeerUpX86_64Finish
import Proofs.HeapAllocX86_64Memory
import Proofs.GossipPeerUpX86_64Open
namespace Libp2p.GossipPeerUp.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem join {x y : List Block} (h : Chain r b s q t u x) {v : Cpu}
    (g : Chain r b s q u v y) : Chain r b s q t v (x ++ y) := by
  induction x generalizing t with
  | nil => change t = u at h; subst t; exact g
  | cons k ks ih =>
    obtain ⟨a,p,tail⟩ := h
    exact ⟨a,p,ih tail⟩

def Done (b : Word) (s t : Cpu) (q : Request) :=
  Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q

theorem completeOpen (e : Boundary r b s q) (nz : opened q ≠ 0)
    (d : Live s t (b+272)) (mem : t.mem = resolveMem b s q)
    (st : Stable (Rest s q) (saved s q) (resolveMem b s q)) :
    ∃ z, Chain r b s q t z [.code resolvePath,.resolve,.code publishPath,.code finishPath] ∧
      Done b s z q := by
  obtain ⟨v,part,pc,running,sp,held,memory,p0,p1,p2⟩ := stepResolve e d mem st
  have passed : v.mem = write (resolveMem b s q) (link s) (b+292) := memory
  have back : ret v = (b+292) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : resolveArgs b s v q := ⟨⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  obtain ⟨w,indx,l,m⟩ := resolveReturn e nz args held
  have st1 : Stable (Rest s q) (saved s q) (resolved b s q) :=
    packet (linkRest st (b+292)) (indexOf q) 48 (by decide)
  have readIndex : read (resolved b s q) (frame s+112) = indexOf q := stored _ _ _
  obtain ⟨y,pub,d1,m1⟩ := stepPublish e l m st1 readIndex
  have st2 := wrote st1 (p:=ptr s+peer q+80) (v:=indexOf q)
    (fun _ h => .inr (.inr (.inl (peerWithin (s:=s) e.valid 80 (by decide) h))))
  obtain ⟨z,f,abi,code,final,foot⟩ := finish e d1 m1 st2
  refine ⟨z,⟨v,part,w,indx,y,pub,z,f,rfl⟩,abi,code,?_,foot⟩
  simp only [result,reference,if_neg nz]
  exact final

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Done b s t q ∧ Correct q := by
  obtain ⟨t,path,d,mem,st,good⟩ := tryOpen e
  unfold Run route
  by_cases zero : opened q = 0
  · rw [if_pos zero] at d ⊢
    obtain ⟨z,f,abi,code,final,foot⟩ := finish e d mem st
    have tail : Chain r b s q t z [.code finishPath] := ⟨z,f,rfl⟩
    refine ⟨z,join path tail,⟨abi,code,?_,foot⟩,correct e.valid good⟩
    simp only [result,reference,if_pos zero]
    exact final
  · rw [if_neg zero] at d ⊢
    obtain ⟨z,tail,done⟩ := completeOpen e zero d mem st
    exact ⟨z,join path tail,done,correct e.valid good⟩

end Libp2p.GossipPeerUp.X86_64
