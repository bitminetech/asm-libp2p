import Models.RpcSubARM64Events
import Models.RpcSubARM64Decoder

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def flagEvents (c : Call) (ix : Nat) :=
  subscriptionEvents c ++ topicRowEvents c ++ subscribedEvents c ix

def compareEvents (c : Call) (f : Fields) (ix : Nat) :=
  flagEvents c ix ++ transitionEvents c ++
    if member c.a.q ix &&& 1 = f.subscribe then
      inactiveEvents c ++ if f.subscribe = 0 then [] else refreshEvents c
    else []

end Libp2p.RpcSub.ARM64
