import Models.RpcMsgRISCV64Sites
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Call.allocation (c : Call) (f : Fields) : HeapAlloc.RISCV64.Call :=
  ⟨c.alloc,c.a.state,c.frame+80,c.frame+472,c.frame,c.allocRet,messageHeap c.a.q f⟩

def AllocEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ (f : Fields), HeapAlloc.Valid (messageHeap c.a.q f) →
    ∀ t : Machine, Stable p s t → Same c p s t → AllocSite c t →
    HeapAlloc.Inputs (view p t).read64 c.a.state (c.frame+80) (messageHeap c.a.q f) →
    HeapAlloc.RISCV64.Boundary (c.allocation f) p t

structure AllocRun (c : Call) (p : Mapping) (f : Fields) (t u : Machine) : Prop where
  entry : HeapAlloc.RISCV64.Boundary (c.allocation f) p t
  site : AllocSite c t
  ran : HeapAlloc.RISCV64.Run (c.allocation f) t u

end Libp2p.RpcMsg.RISCV64
