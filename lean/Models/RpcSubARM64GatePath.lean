import Models.RpcSubARM64Events
import Models.RpcSubARM64Decoder

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def gateEvents (c : Call) :=
  leadEvents c ++ peerAddressEvents c ++ rememberPeerEvents c ++ emptyFieldsEvents c

def absent (f : Fields) := f.topic.size = 0 ∨ 256 < f.topic.size
instance (f : Fields) : Decidable (absent f) := by unfold absent;infer_instance

def checkEvents (c : Call) (f : Fields) :=
  getSizeEvents c ++ emptyTopicEvents c ++
        if f.topic.size = 0 then [] else longTopicEvents c

end Libp2p.RpcSub.ARM64
