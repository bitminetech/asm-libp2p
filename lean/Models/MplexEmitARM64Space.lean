import Models.MplexEmitARM64Calls
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Space (P : Word → Prop) (v : Invocation) (s : State) : Prop :=
  match v.job with
  | .header _ => ∀ a, (MplexHeader.ARM64.MayWrite s a) → P a
  | .consume _ r => ∀ x, ChunkTake.ARM64.owned s r x → P x

end Libp2p.MplexEmit.ARM64
