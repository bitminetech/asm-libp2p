import Models.MplexFrameHistory
import Models.MplexFrameRISCV64Sites
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def FindEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → FindSite c t →
    preparedState c.a (view p s) (project c.a (view p t)) →
    QueryData c.a c.frame (view p t) → MuxFind.RISCV64.Boundary p t c.find c.a.state (c.frame+64) (c.frame+88) c.findRet (query c.a.q)

structure FindRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : MuxFind.RISCV64.Boundary p t c.find c.a.state (c.frame+64) (c.frame+88) c.findRet (query c.a.q)
  site : FindSite c t
  input : QueryData c.a c.frame (view p t)
  ran : MuxFind.RISCV64.Run t u c.find c.a.state (c.frame+64) (c.frame+88) c.findRet (query c.a.q)
  bound : (MuxFind.RISCV64.publicTrace c.find c.a.state (c.frame+64) (c.frame+88) (query c.a.q)).length ≤ 11 * c.a.q.chain.length + 11

end Libp2p.MplexFrame.RISCV64
