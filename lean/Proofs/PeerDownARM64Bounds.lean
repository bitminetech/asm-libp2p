import Requirements.PeerDownARM64Equal
import Proofs.PeerDownARM64Unique
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel


theorem localBound : localSteps c ≤ 61 := by
  unfold localSteps choice
  repeat
    first | exact of_decide_eq_true rfl | split


end Libp2p.PeerDown.ARM64
