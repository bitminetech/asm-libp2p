import Proofs.StreamFreeReference
import Proofs.OnStreamCloseARM64Ready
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

theorem grantWord (e : CallBoundary b s q) (n : Nat) (fit : n+8 ≤ q.extent) :
    s.mem.canWrite (ptr s+word n) 8 = true := (e.stateRights n fit).2


end Libp2p.StreamFree.ARM64
