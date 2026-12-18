import Proofs.OnOpenStreamX86_64PeerMemory
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Ranges
namespace Libp2p.OnOpenStream.X86_64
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


local instance placePeerAnswer : Peer.X86_64.Placement := peerPlacement

theorem lookupRead (e : Boundary r b s q) :
    read (looked b s q) (frame s+88) = peer q :=
  by
  rw [← lookupResult e]
  exact stored (Peer.X86_64.leafMemory (b-100096) (invoke s (b+48) (arg s+16) (frame s+88) (saved s)) q.peers) _ _


end Libp2p.OnOpenStream.X86_64
