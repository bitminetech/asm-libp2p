import Models.RpcSubDeparture
import Models.RpcSubARM64Updates
import Models.RpcSubARM64Leave
import Models.RpcSubARM64Events
import Models.RpcSubARM64Decoder

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def meshEvents (c : Call) (i : Nat) := meshBitEvents c (c.a.sub i) ++ offMeshEvents c
def removeEvents (c : Call) := removeArgsEvents c ++ removeCallEvents c
def tidyEvents (c : Call) (i : Nat) :=
  dropFanoutEvents c (c.a.sub i) (c.a.topic i) ++ dropSubscriberEvents c (c.a.topic i) ++
    checkUnusedEvents c (c.a.topic i) ++ keepRowEvents c ++
    if unused c.a.q i then releaseEvents c (c.a.topic i) else []

end Libp2p.RpcSub.ARM64
