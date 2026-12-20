import Models.RpcPartialX86_64Events
import Models.RpcPartialX86_64Decoder

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def packEvents (c : Call) (f : Fields) :=
  startTopicEvents c ++ stageBytesEvents c (c.a.state + word (c.a.q.offset+f.topic.start))
    (c.frame+208) (topic c.a.q f).length ++ hashArgsEvents c ++ digestCallEvents c
def locateEvents (c : Call) := findArgsEvents c ++ findCallEvents c

end Libp2p.RpcPartial.X86_64
