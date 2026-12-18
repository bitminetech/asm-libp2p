import Proofs.GossipPeerUpARM64PathResolve
import Proofs.GossipPeerUpARM64PathPublish
import Proofs.GossipPeerUpARM64Finish
import Proofs.GossipPeerUpARM64Open
namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem join {x y : List Block} (h : Chain b s q t u x) {v : State}
    (g : Chain b s q u v y) : Chain b s q t v (x ++ y) := by
  induction x generalizing t with
  | nil => change t = u at h; subst t; exact g
  | cons k ks ih =>
    obtain ⟨a,p,tail⟩ := h
    exact ⟨a,p,ih tail⟩

def Done (b : Word) (s t : State) (q : Request) :=
  Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q

theorem completeOpen (e : CallBoundary b s q) (nz : opened q ≠ 0)
    (d : Live s t (b+212)) (mem : t.mem = resolveMem b s q)
    (st : Stable (Rest s q) (saved s q) (resolveMem b s q)) :
    ∃ z, Chain b s q t z [.code resolvePath,.resolve,.code publishPath,.code finishPath] ∧
      Done b s z q := by
  obtain ⟨v,part,held,memory,p0,p1,p2,lr⟩ := stepResolve e d mem st
  have passed : v.mem = resolveMem b s q := memory
  have args : resolveArgs b s v q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩,p2⟩
  obtain ⟨w,indx,l,m⟩ := resolveReturn e nz args held
  have st1 : Stable (Rest s q) (saved s q) (resolved b s q) :=
    packet (st) (indexOf q) 48 (by decide)
  have readIndex : Memory.read64 (resolved b s q) (frame s+96) = indexOf q := readWordWrite _ _ _
  obtain ⟨y,pub,d1,m1⟩ := stepPublish e l m st1 readIndex
  have st2 := st1.word (p:=ptr s+peer q+80) (v:=indexOf q)
    (fun _ h => .inr (.inl (peerWithin (s:=s) e.valid 80 (by decide) h)))
  obtain ⟨z,f,abi,code,final,foot⟩ := finish e d1 m1 st2
  refine ⟨z,⟨v,part,w,indx,y,pub,z,f,rfl⟩,abi,code,?_,foot⟩
  simp only [result,reference,if_neg nz]
  exact final

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Done b s t q ∧ Correct q := by
  obtain ⟨t,path,d,mem,st,good⟩ := tryOpen e
  unfold Run route
  by_cases zero : opened q = 0
  · rw [if_pos zero] at d ⊢
    obtain ⟨z,f,abi,code,final,foot⟩ := finish e d mem st
    have tail : Chain b s q t z [.code finishPath] := ⟨z,f,rfl⟩
    refine ⟨z,join path tail,⟨abi,code,?_,foot⟩,correct e.valid good⟩
    simp only [result,reference,if_pos zero]
    exact final
  · rw [if_neg zero] at d ⊢
    obtain ⟨z,tail,done⟩ := completeOpen e zero d mem st
    exact ⟨z,join path tail,done,correct e.valid good⟩

end Libp2p.GossipPeerUp.ARM64
