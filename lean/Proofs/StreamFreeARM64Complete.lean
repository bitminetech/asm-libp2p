import Proofs.StreamFreeARM64Return
import Proofs.StreamFreeARM64Gossip
import Proofs.StreamFreeARM64Owner
import Proofs.StreamFreeARM64Next
import Proofs.StreamFreeARM64Restore
import Proofs.StreamFreeARM64Nested
namespace Libp2p.StreamFree.ARM64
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

def Done (b : Word) (s t : State) (q : Request) :=
  Preserved s t ∧ Agrees b s t q ∧ Footprint s t q

theorem conclude (e : CallBoundary b s q) (d : Live s t (b+260))
    (mem : t.mem = result b s q) (h : Stable (Rest s q) (saved s) (result b s q)) :
    ∃ v, Part b s q exitPath t v ∧ Done b s v q := by
  rw [← mem] at h
  have ch := allChanges h
  obtain ⟨v,tail,abi,zero,same⟩ := restore e d.pc d.running d.sp d.env d.regs ch (keep0 e h) (keep8 e h)
  refine ⟨v,tail,abi,⟨zero,same.trans mem⟩,?_⟩
  unfold Footprint
  rw [same]
  exact ⟨ch.1,ch.2.2.2⟩

theorem install (e : CallBoundary b s q) (d : Live s t (b+136))
    (mem : t.mem = unlinked b s q) (h : Stable (Rest s q) (saved s) (unlinked b s q))
    (p : ptr t = ptr s) (src : arg t = arg s) :
    ∃ v, Chain b s q t v (update q) ∧ Done b s v q := by
  obtain ⟨x,part,l,m,st,input,dest,num,noneVal,prior⟩ := ownerRun e d mem h p src
  unfold update finish
  by_cases skip : word (gossip q) = 0
  · rw [if_pos skip] at l ⊢
    have eq : result b s q = detached b s q := by
      unfold result reference
      rw [if_pos skip]
      rfl
    rw [← eq] at m prior
    obtain ⟨v,tail,done⟩ := conclude e l m prior
    exact ⟨v,⟨x,part,v,tail,rfl⟩,done⟩
  · rw [if_neg skip] at l ⊢
    obtain ⟨y,g,live,done,_,_,changes⟩ := gossipRun e l m prior st input dest skip num noneVal
    obtain ⟨v,tail,ok⟩ := conclude e live done changes
    exact ⟨v,⟨x,part,y,g,v,tail,rfl⟩,ok⟩

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ Agrees b s t q ∧ Footprint s t q := by
  obtain ⟨a,x,start,run1,l,m⟩ := resetReturn e
  obtain ⟨b1,y,call1,run2,l1,m1⟩ := rpcReturn e l m
  obtain ⟨c,z,call2,run3,l2,m2⟩ := proposalsReturn e l1 m1
  obtain ⟨w,part,d,mem,p,src,dest,h⟩ := restoreRun e l2 m2
  unfold Run route detachPath
  by_cases skip : word (right q) = 0
  · rw [if_pos skip] at d ⊢
    have eq : unlinked b s q = retired b s q := by simp only [unlinked,unlink,if_pos skip]
    rw [← eq] at mem h
    obtain ⟨v,f,done⟩ := install e d mem h p src
    exact ⟨v,⟨a,start,x,run1,b1,call1,y,run2,c,call2,z,run3,w,part,f⟩,done⟩
  · rw [if_neg skip] at d ⊢
    obtain ⟨u,g,l3,m3,p3,src3,h3⟩ := nextRun e d mem h p src dest skip
    obtain ⟨v,f,done⟩ := install e l3 m3 h3 p3 src3
    exact ⟨v,⟨a,start,x,run1,b1,call1,y,run2,c,call2,z,run3,w,part,u,g,f⟩,done⟩

end Libp2p.StreamFree.ARM64
