import Models.RpcMsgX86_64Events
import Models.RpcMsgX86_64Decoder

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def gateEvents (c : Call) :=
  leadEvents c ++ peerAddressEvents c ++ rememberPeerEvents c ++ emptyFieldsEvents c

def absent (f : Fields) := f.topic.size = 0 ∨ 256 < f.topic.size
instance (f : Fields) : Decidable (absent f) := by unfold absent;infer_instance

def checkEvents (c : Call) (f : Fields) :=
  getSizeEvents c ++ emptyTopicEvents c ++
        if f.topic.size = 0 then [] else longTopicEvents c

end Libp2p.RpcMsg.X86_64
