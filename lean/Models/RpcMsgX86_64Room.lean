import Models.RpcMsgX86_64ExtraEvents
import Models.RpcMsgX86_64Events
import Models.RpcMsgX86_64Decoder

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def roomEvents (c : Call) (f : Fields) :=
  saveSlotEvents c ++ readSpaceEvents c ++ requiredEvents c ++ enoughEvents c ++
    if fits c.a.q f then allocArgsEvents c ++ allocCallEvents c else overflowEvents c

end Libp2p.RpcMsg.X86_64
