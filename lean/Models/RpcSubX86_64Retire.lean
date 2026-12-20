import Models.RpcSubDeparture
import Models.RpcSubX86_64Updates
import Models.RpcSubX86_64Leave
import Models.RpcSubX86_64Events
import Models.RpcSubX86_64Decoder

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def meshEvents (c : Call) (i : Nat) := meshBitEvents c (c.a.sub i) ++ offMeshEvents c
def removeEvents (c : Call) := removeArgsEvents c ++ removeCallEvents c
def tidyEvents (c : Call) (i : Nat) :=
  dropFanoutEvents c (c.a.sub i) (c.a.topic i) ++ dropSubscriberEvents c (c.a.topic i) ++
    checkUnusedEvents c (c.a.topic i) ++ keepRowEvents c ++
    if unused c.a.q i then releaseEvents c (c.a.topic i) else []

end Libp2p.RpcSub.X86_64
