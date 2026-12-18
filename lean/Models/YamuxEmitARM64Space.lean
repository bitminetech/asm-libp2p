import Models.YamuxEmitARM64Calls
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Space (P : Word → Prop) (v : Invocation) (s : State) : Prop :=
  match v.job with
  | .header _ => ∀ j < 12, P (s.readReg64 .x4+word j)
  | .consume _ r => ∀ x, ChunkTake.ARM64.owned s r x → P x

end Libp2p.YamuxEmit.ARM64
