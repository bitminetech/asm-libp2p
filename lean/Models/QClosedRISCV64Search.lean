import Models.QClosedHistory
import Models.QClosedRISCV64Sites
noncomputable section

namespace Libp2p.QClosed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def Call.lookup (c : Call) : QConnOf.RISCV64.Call :=
  ⟨c.search,c.a.state,c.a.input,c.frame+48,c.searchRet,c.a.q.lookup⟩

def SearchEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → SearchSite c t →
    initial c.a (view p s) (project c.a (view p t)) →
    QConnOf.RISCV64.Entry c.lookup p t

structure SearchRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : QConnOf.RISCV64.Entry c.lookup p t
  site : SearchSite c t
  ran : QConnOf.RISCV64.Run c.lookup t u


end Libp2p.QClosed.RISCV64
