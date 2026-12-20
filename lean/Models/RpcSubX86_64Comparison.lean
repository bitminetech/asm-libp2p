import Models.RpcSubX86_64Events
import Models.RpcSubX86_64Decoder

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def flagEvents (c : Call) (ix : Nat) :=
  subscriptionEvents c ++ topicRowEvents c ++ subscribedEvents c ix

def compareEvents (c : Call) (f : Fields) (ix : Nat) :=
  flagEvents c ix ++ transitionEvents c ++
    if member c.a.q ix &&& 1 = f.subscribe then
      inactiveEvents c ++ if f.subscribe = 0 then [] else refreshEvents c
    else []

end Libp2p.RpcSub.X86_64
