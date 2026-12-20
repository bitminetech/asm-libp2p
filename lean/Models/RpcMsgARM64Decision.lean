import Models.RpcMsgARM64ExtraEvents
import Models.RpcMsgARM64Events
import Models.RpcMsgARM64Decoder

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def decisionEvents (c : Call) (f : Fields) :=
  getIndexEvents c ++ missingEvents c ++
    if index c.a.q f = -1 then [] else
      locateRowEvents c ++ inspectRowEvents c (c.a.topic (index c.a.q f).toNat) ++ inactiveEvents c

def inspectSigningEvents (c : Call) (f : Fields) :=
  readFlagEvents c ++ signedFieldEvents c ++
    if f.signing = 0 then readLimitEvents c ++ smallDataEvents c else []

end Libp2p.RpcMsg.ARM64
