import Models.RpcMsgX86_64Invalid
import Models.RpcMsgX86_64ExtraEvents
import Models.RpcMsgX86_64Events
import Models.RpcMsgX86_64Decoder

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def rejectEvents (c : Call) := scoreArgsEvents c ++ invalidCallEvents c

structure Rejection (rights : Rights) (c : Call) (f : Fields) (s t : Cpu) (es : InvalidTrace) : Prop where
  steps : ∃ a b, Segment rights c.base s (rejectEvents c) a ∧
    InvalidRun rights c (index c.a.q f).toNat a b es ∧ Segment rights c.base b (rejectedEvents c) t

end Libp2p.RpcMsg.X86_64
