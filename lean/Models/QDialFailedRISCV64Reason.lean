import Models.QDialFailedHistory
import Models.QDialFailedRISCV64Sites
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def ReasonEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → ReasonSite c t →
    initial c.a (view p s) (project c.a (view p t)) →
    QReason.RISCV64.Entry p t c.reason (c.a.input+8) (c.frame+40) c.reasonRet

structure ReasonRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : QReason.RISCV64.Entry p t c.reason (c.a.input+8) (c.frame+40) c.reasonRet
  site : ReasonSite c t
  ran : QReason.RISCV64.Run p t u c.reason (c.a.input+8) (c.frame+40) c.reasonRet


end Libp2p.QDialFailed.RISCV64
