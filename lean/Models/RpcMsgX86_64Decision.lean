import Models.RpcMsgX86_64ExtraEvents
import Models.RpcMsgX86_64Events
import Models.RpcMsgX86_64Decoder

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def decisionEvents (c : Call) (f : Fields) :=
  getIndexEvents c ++ missingEvents c ++
    if index c.a.q f = -1 then [] else
      locateRowEvents c ++ inspectRowEvents c (c.a.topic (index c.a.q f).toNat) ++ inactiveEvents c

def inspectSigningEvents (c : Call) (f : Fields) :=
  readFlagEvents c ++ signedFieldEvents c ++
    if f.signing = 0 then readLimitEvents c ++ smallDataEvents c else []

end Libp2p.RpcMsg.X86_64
