import Models.RpcSubX86_64Pack
import Models.RpcSubX86_64Digest
import Models.RpcSubX86_64Find
import Models.RpcSubX86_64Events
import Models.RpcSubX86_64Decoder

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



structure Search (rights : Rights) (c : Call) (f : Fields) (s t : Cpu) : Prop where
  steps : ∃ a b d, Segment rights c.base s (packEvents c f) a ∧
    DigestRun c (topic c.a.q f) a b ∧ Segment rights c.base b (locateEvents c) d ∧
    FindRun rights c f d t

end Libp2p.RpcSub.X86_64
