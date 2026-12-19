import Requirements.PeerDownX86_64Equal
import Proofs.PeerDownX86_64Unique
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel


theorem localBound : localSteps c ≤ 69 := by
  unfold localSteps choice
  repeat
    first | exact of_decide_eq_true rfl | split


end Libp2p.PeerDown.X86_64
