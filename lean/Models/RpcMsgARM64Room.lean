import Models.RpcMsgARM64ExtraEvents
import Models.RpcMsgARM64Events
import Models.RpcMsgARM64Decoder

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def roomEvents (c : Call) (f : Fields) :=
  saveSlotEvents c ++ readSpaceEvents c ++ requiredEvents c ++ enoughEvents c ++
    if fits c.a.q f then allocArgsEvents c ++ allocCallEvents c else overflowEvents c

end Libp2p.RpcMsg.ARM64
