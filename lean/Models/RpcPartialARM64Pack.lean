import Models.RpcPartialARM64Events
import Models.RpcPartialARM64Decoder

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def packEvents (c : Call) (f : Fields) :=
  startTopicEvents c ++ stageBytesEvents c (c.a.state + word (c.a.q.offset+f.topic.start))
    (c.frame+208) (topic c.a.q f).length ++ hashArgsEvents c ++ digestCallEvents c
def locateEvents (c : Call) := findArgsEvents c ++ findCallEvents c

end Libp2p.RpcPartial.ARM64
