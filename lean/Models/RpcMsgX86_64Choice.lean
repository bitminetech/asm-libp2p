import Models.RpcMsgX86_64ExtraEvents
import Models.RpcMsgX86_64Events
import Models.RpcMsgX86_64Decoder

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def vacancyEvents (c : Call) (i : Nat) : List Word → List Observation
  | [] => fullEvents c
  | e :: es => fullEvents c ++ checkRowEvents c i ++ vacantEvents c ++
    if e >>> 32 = 0 then [] else advanceRowEvents c ++ nextSlotEvents c ++ vacancyEvents c (i+1) es

def choiceEvents (c : Call) := freeArgsEvents c ++ vacancyEvents c 0 c.a.q.heads

end Libp2p.RpcMsg.X86_64
