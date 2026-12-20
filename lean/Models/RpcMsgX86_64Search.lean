import Models.RpcMsgX86_64Pack
import Models.RpcMsgX86_64Digest
import Models.RpcMsgX86_64Find
import Models.RpcMsgX86_64Events
import Models.RpcMsgX86_64Decoder

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



structure Search (rights : Rights) (c : Call) (f : Fields) (s t : Cpu) : Prop where
  steps : ∃ a b d, Segment rights c.base s (packEvents c f) a ∧
    DigestRun c (topic c.a.q f) a b ∧ Segment rights c.base b (locateEvents c) d ∧
    FindRun rights c f d t

end Libp2p.RpcMsg.X86_64
