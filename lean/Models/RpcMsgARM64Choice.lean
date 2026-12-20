import Models.RpcMsgARM64ExtraEvents
import Models.RpcMsgARM64Events
import Models.RpcMsgARM64Decoder

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def vacancyEvents (c : Call) (i : Nat) : List Word → List Observation
  | [] => fullEvents c
  | e :: es => fullEvents c ++ checkRowEvents c i ++ vacantEvents c ++
    if e >>> 32 = 0 then [] else advanceRowEvents c ++ nextSlotEvents c ++ vacancyEvents c (i+1) es

def choiceEvents (c : Call) := freeArgsEvents c ++ vacancyEvents c 0 c.a.q.heads

end Libp2p.RpcMsg.ARM64
