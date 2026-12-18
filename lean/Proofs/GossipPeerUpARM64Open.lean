import Proofs.GossipPeerUpARM64PathPlan
import Proofs.GossipPeerUpARM64PathSubmit
import Proofs.GossipPeerUpARM64PathInspect
import Proofs.GossipPeerUpARM64Reset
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



theorem configs (e : CallBoundary b s q) (j : Nat) (hj : j+8 ≤ q.extent) :
    Memory.read64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (cleared b s q) (frame s+48) (conn q)) (frame s+56) 2) (frame s+64) 0) (frame s+72) 0) (ptr s+word j) = Memory.read64 (cleared b s q) (ptr s+word j) := by
  have st0 : Stable (localBytes s) (cleared b s q) (cleared b s q) := Stable.refl _ _
  have st1 := st0.word (p:=frame s+48) (v:=conn q) (fun _ h => subrange 48 (by decide) h)
  have st2 := st1.word (p:=frame s+56) (v:=2) (fun _ h => subrange 56 (by decide) h)
  have st3 := st2.word (p:=frame s+64) (v:=0) (fun _ h => subrange 64 (by decide) h)
  have st4 := st3.word (p:=frame s+72) (v:=0) (fun _ h => subrange 72 (by decide) h)
  exact stackReadState e st4 j hj

def opening : List Block := resetting ++ [.code planPath,.code submitPath,.attempt,.code inspectPath]
theorem tryOpen (e : CallBoundary b s q) :
    ∃ t, Chain b s q s t opening ∧ Live s t (if opened q = 0 then (b+248) else (b+212)) ∧
      t.mem = resolveMem b s q ∧ Stable (Rest s q) (saved s q) (resolveMem b s q) ∧
      StreamOpen.Correct q.stream := by
  obtain ⟨x,path,d,mem⟩ := resetRing e
  obtain ⟨y,plan,d1,m1,p⟩ := stepPlan e d mem (clearedSafe e) e.clearedFields
  have st := packet (clearedSafe e) (conn q) 0 (by decide)
  have v12 := (configs e 1160 (by have := peerRange e.valid; omega)).trans e.clearedFields.v12
  have v13 := (configs e 1208 (by have := peerRange e.valid; omega)).trans e.clearedFields.v13
  obtain ⟨v,part,held,memory,p0,p1,p2,lr⟩ := stepSubmit e d1 m1 st v12 v13 p
  have passed : v.mem = attemptMem b s q := by
    obtain ⟨target,tag,list,cnt,_⟩ := e.valid.gossip
    unfold attemptMem pack
    rw [target,tag,list,cnt]
    exact memory
  have args : attemptArgs b s v q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩,p2⟩

  obtain ⟨w,att,d2,m2,change,correct⟩ := attemptReturn e args held
  obtain ⟨t,inspect,d3,m3⟩ := stepInspect e d2 m2 change (openingValue b s q)
  obtain ⟨a,one,b',two,c,three,x0,four,eq⟩ := path
  subst x0
  exact ⟨t,⟨a,one,b',two,c,three,x,four,y,plan,v,part,w,att,t,inspect,rfl⟩,d3,m3,change,correct⟩

end Libp2p.GossipPeerUp.ARM64
