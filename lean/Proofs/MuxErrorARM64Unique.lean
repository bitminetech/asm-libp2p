import Proofs.MuxErrorARM64Complete

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem Execution.unique {a b : Report} (x : Execution c s a t) (y : Execution c s b u) : t = u := by
  obtain ⟨_,_,l,r,last⟩ := x
  obtain ⟨_,_,l',r',last'⟩ := y
  cases segment_unique l l' rfl
  cases r.ran.unique r'.ran
  exact segment_unique last last' rfl


end Libp2p.MuxError.ARM64
