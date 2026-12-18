import Proofs.GossipPeerUpX86_64PathPrepare
import Proofs.GossipPeerUpX86_64Wipe
import Proofs.GossipPeerUpX86_64Indices
import Proofs.HeapAllocX86_64Memory
import Proofs.GossipPeerUpX86_64Start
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



theorem stackReadState (e : Boundary r b s q) (h : Stable (localBytes s) m n) (j : Nat)
    (hj : j+8 ≤ q.extent) : read n (ptr s+word j) = read m (ptr s+word j) :=
  h.read (fun _ l g => (e.stackApart _ (.inl g)) (sub j hj l))

theorem widthReady (e : Boundary r b s q) : read (located b s q) (ptr s+1176) = word q.width := by
  have st : Stable (localBytes s) (write (lookupMem s q) (link s) (b+80)) (located b s q) :=
    wrote (self _ _) (p:=(frame s+64)) (v:=ring q) (fun _ h => sub 64 (by decide) h)
  exact (stackReadState e st 1176 (by have := peerRange e.valid; omega)).trans e.resetFields

def resetting : List Block := [.code savePath,.lookup,.code preparePath,.wipe]

theorem resetRing (e : Boundary r b s q) :
    ∃ t, Chain r b s q s t resetting ∧ Live s t (b+143) ∧ t.mem = cleared b s q := by
  obtain ⟨x,save,pc,running,sp,held,memory,p0,p1,p2⟩ := start e
  have passed : x.mem = write (lookupMem s q) (link s) (b+80) := memory
  have back : ret x = (b+80) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : lookupArgs b s x q := ⟨⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  obtain ⟨y,look,d,loc⟩ := lookupReturn e args held
  have st : Stable (Rest s q) (saved s q) (located b s q) := packet (resetSafe e) (ring q) 0 (by decide)
  obtain ⟨v,part,pc,running,sp,held,memory,p0,p1⟩ := stepPrepare e d loc st (widthReady e) (slot0 b s q)
  have passed : v.mem = write (wipeMem b s q) (link s) (b+143) := memory
  have back : ret v = (b+143) := by
    unfold ret
    rw [sp,passed]
    exact stored _ _ _
  have args : wipeArgs b s v q := ⟨pc,running,sp,back,p0,p1,passed,held.2.2.2.2.2.2.2.2.2.1⟩

  obtain ⟨t,wipe,del,m⟩ := wipeReturn e args held
  exact ⟨t,⟨x,save,y,look,v,part,t,wipe,rfl⟩,del,m⟩

end Libp2p.GossipPeerUp.X86_64
