import Models.RpcSubARM64Pack
import Models.RpcSubARM64Digest
import Models.RpcSubARM64Find
import Models.RpcSubARM64Events
import Models.RpcSubARM64Decoder

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



structure Search (c : Call) (f : Fields) (s t : State) : Prop where
  steps : ∃ a b d, Segment c.base s (packEvents c f) a ∧
    DigestRun c (topic c.a.q f) a b ∧ Segment c.base b (locateEvents c) d ∧
    FindRun c f d t

end Libp2p.RpcSub.ARM64
