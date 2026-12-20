import Models.RpcSubARM64Events
import Models.RpcSubARM64Decoder

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def vacancyEvents (c : Call) (i : Nat) : List TopicFind.Entry → List Observation
  | [] => fullEvents c
  | e :: es => fullEvents c ++ checkRowEvents c i ++ vacantEvents c ++
    if e.used then advanceRowEvents c ++ nextSlotEvents c ++ vacancyEvents c (i+1) es else []

def choiceEvents (c : Call) (f : Fields) :=
  getIndexEvents c ++ foundEvents c ++
    if index c.a.q f = -1 then getSubscriptionEvents c ++ missingEvents c ++
      if f.subscribe = 0 then [] else freeArgsEvents c ++ vacancyEvents c 0 c.a.q.entries
    else []

end Libp2p.RpcSub.ARM64
