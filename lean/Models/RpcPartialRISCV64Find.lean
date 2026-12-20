import Models.RpcPartialRISCV64Sites
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def FindEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ (f : Fields), TopicFind.Valid (query c.a.q f) → ∀ t : Machine, Stable p s t → Same c p s t →
    FindSite c t → TopicFind.DataAt (view p t).read64 (view p t).read8 c.a.state (c.frame+192) (query c.a.q f) →
    TopicFind.RISCV64.Boundary p t c.find c.a.state (c.frame+192) (c.frame+464) c.findRet (query c.a.q f)

structure FindRun (c : Call) (p : Mapping) (f : Fields) (t u : Machine) : Prop where
  entry : TopicFind.RISCV64.Boundary p t c.find c.a.state (c.frame+192) (c.frame+464) c.findRet (query c.a.q f)
  site : FindSite c t
  ran : TopicFind.RISCV64.Run t u c.find c.a.state (c.frame+192) (c.frame+464) c.findRet (query c.a.q f)

end Libp2p.RpcPartial.RISCV64
