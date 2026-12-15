import Proofs.QFinNotifyARM64Memory
import Proofs.StreamRemoteFinTests
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.QFinNotify.ARM64
open Libp2p.StreamRemoteFin
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

def Check (b : Word) (s : State) (q : Request) :=
  Located b s (path q) ∧ trace b s (path q) = events b s q ∧
  Preserved s (roll b s (path q)) ∧ ptr (roll b s (path q)) = status q ∧
  (roll b s (path q)).mem = result s q

theorem high (q : Request) : ((VarintLength.ARM64.compareFlags q.kind 1).c &&
    !(VarintLength.ARM64.compareFlags q.kind 1).z) = decide (¬mirror q) := by
  rw [OnStreamClose.ARM64.carry,OnStreamClose.ARM64.compare_z]
  apply Bool.eq_iff_iff.mpr
  simp [mirror];bv_omega

end Libp2p.QFinNotify.ARM64
