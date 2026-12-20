import Models.RpcMsgARM64Sites

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def AllocEnvironment (c : Call) (s : State) :=
  ∀ (f : Fields), HeapAlloc.Valid (messageHeap c.a.q f) →
    ∀ t : State, Same c s t.mem → t.status = .Running → AllocSite c t →
    HeapAlloc.Inputs t.mem.read64 c.a.state (c.frame+80) (messageHeap c.a.q f) →
    HeapAlloc.ARM64.CallBoundary c.alloc t (messageHeap c.a.q f)

structure AllocRun (c : Call) (f : Fields) (t u : State) : Prop where
  entry : HeapAlloc.ARM64.CallBoundary c.alloc t (messageHeap c.a.q f)
  site : AllocSite c t
  ran : HeapAlloc.ARM64.Run c.alloc t u (messageHeap c.a.q f)

end Libp2p.RpcMsg.ARM64
