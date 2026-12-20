import Models.RpcPartialARM64Pack
import Models.RpcPartialARM64Digest
import Models.RpcPartialARM64Find
import Models.RpcPartialARM64Events
import Models.RpcPartialARM64Decoder

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



structure Search (c : Call) (f : Fields) (s t : State) : Prop where
  steps : ∃ a b d, Segment c.base s (packEvents c f) a ∧
    DigestRun c (topic c.a.q f) a b ∧ Segment c.base b (locateEvents c) d ∧
    FindRun c f d t

end Libp2p.RpcPartial.ARM64
