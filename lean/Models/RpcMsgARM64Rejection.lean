import Models.RpcMsgARM64Invalid
import Models.RpcMsgARM64ExtraEvents
import Models.RpcMsgARM64Events
import Models.RpcMsgARM64Decoder

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def rejectEvents (c : Call) := scoreArgsEvents c ++ invalidCallEvents c

structure Rejection (c : Call) (f : Fields) (s t : State) (es : InvalidTrace) : Prop where
  steps : ∃ a b, Segment c.base s (rejectEvents c) a ∧
    InvalidRun c (index c.a.q f).toNat a b es ∧ Segment c.base b (rejectedEvents c) t

end Libp2p.RpcMsg.ARM64
