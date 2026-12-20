import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcMsgX86_64Sites

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

open Crypto.X86_64 (byteView)


def AllocEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ (f : Fields), HeapAlloc.Valid (messageHeap c.a.q f) →
    ∀ t : Cpu, Same c s t.mem → t.ms = none → AllocSite c t →
    HeapAlloc.Inputs (byteView t.mem).read64 c.a.state (c.frame+80) (messageHeap c.a.q f) →
    HeapAlloc.X86_64.Boundary rights c.alloc t (messageHeap c.a.q f)

structure AllocRun (rights : Rights) (c : Call) (f : Fields) (t u : Cpu) : Prop where
  entry : HeapAlloc.X86_64.Boundary rights c.alloc t (messageHeap c.a.q f)
  site : AllocSite c t
  ran : HeapAlloc.X86_64.Run rights c.alloc t u (messageHeap c.a.q f)

end Libp2p.RpcMsg.X86_64
