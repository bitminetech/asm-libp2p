import Models.RpcSubX86_64Events
import Models.RpcSubX86_64Decoder

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def vacancyEvents (c : Call) (i : Nat) : List TopicFind.Entry → List Observation
  | [] => fullEvents c
  | e :: es => fullEvents c ++ checkRowEvents c i ++ vacantEvents c ++
    if e.used then advanceRowEvents c ++ nextSlotEvents c ++ vacancyEvents c (i+1) es else []

def choiceEvents (c : Call) (f : Fields) :=
  getIndexEvents c ++ foundEvents c ++
    if index c.a.q f = -1 then getSubscriptionEvents c ++ missingEvents c ++
      if f.subscribe = 0 then [] else freeArgsEvents c ++ vacancyEvents c 0 c.a.q.entries
    else []

end Libp2p.RpcSub.X86_64
