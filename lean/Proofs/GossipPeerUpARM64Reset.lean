import Proofs.GossipPeerUpARM64PathPrepare
import Proofs.GossipPeerUpARM64Wipe
import Proofs.GossipPeerUpARM64Indices
import Proofs.GossipPeerUpARM64Start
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



theorem stackReadState (e : CallBoundary b s q) (h : Stable (localBytes s) m n) (j : Nat)
    (hj : j+8 ≤ q.extent) : Memory.read64 n (ptr s+word j) = Memory.read64 m (ptr s+word j) :=
  h.read64 (fun l hl g => (e.stackApart _ g) (subrange j hj ⟨⟨l,hl⟩,rfl⟩))

theorem widthReady (e : CallBoundary b s q) : Memory.read64 (located b s q) (ptr s+1176) = word q.width := by
  have st : Stable (localBytes s) (lookupMem s q) (located b s q) :=
    Stable.word (Stable.refl _ _) (p:=(frame s+48)) (v:=ring q) (fun _ h => subrange 48 (by decide) h)
  exact (stackReadState e st 1176 (by have := peerRange e.valid; omega)).trans e.resetFields

def resetting : List Block := [.code savePath,.lookup,.code preparePath,.wipe]

theorem resetRing (e : CallBoundary b s q) :
    ∃ t, Chain b s q s t resetting ∧ Live s t (b+112) ∧ t.mem = cleared b s q := by
  obtain ⟨x,save,held,memory,p0,p1,p2,lr⟩ := start e
  have passed : x.mem = lookupMem s q := memory
  have args : lookupArgs b s x q := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩,p2⟩
  obtain ⟨y,look,d,loc⟩ := lookupReturn e args held
  have st : Stable (Rest s q) (saved s q) (located b s q) := packet (resetSafe e) (ring q) 0 (by decide)
  obtain ⟨v,part,held,memory,p0,p1,lr⟩ := stepPrepare e d loc st (widthReady e) (slot0 b s q)
  have passed : v.mem = wipeMem b s q := memory
  have args : wipeArgs b s v q := ⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩

  obtain ⟨t,wipe,del,m⟩ := wipeReturn e args held
  exact ⟨t,⟨x,save,y,look,v,part,t,wipe,rfl⟩,del,m⟩

end Libp2p.GossipPeerUp.ARM64
