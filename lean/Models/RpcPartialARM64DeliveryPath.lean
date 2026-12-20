import Models.RpcPartialARM64Events
import Models.RpcPartialARM64Decoder

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def flagEvents (c : Call) (ix : Nat) :=
  subscriptionEvents c ++ saveFlagsEvents c ix ++ topicRowEvents c ++ topicMaskEvents c ix

def filterEvents (c : Call) (f : Fields) :=
  let i := index c.a.q f
  getIndexEvents c ++ missingEvents c ++
    (if i = -1 then discardEvents c else
      flagEvents c i.toNat ++ wantedEvents c ++
        if c.a.q.topicFlags i.toNat &&& 4 = 0 then discardEvents c else [])

def deliveryEvents (c : Call) (f : Fields) :=
  filterEvents c f ++ remainingEvents c ++ nothingLeftEvents c

end Libp2p.RpcPartial.ARM64
