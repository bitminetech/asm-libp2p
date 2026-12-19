import Models.MuxErrorHistory
import Models.MuxErrorRISCV64Sites
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Call.inner (c : Call) (q : ConnClose.Request) : ConnClose.RISCV64.Call :=
  ⟨c.close,{c.a.close c.frame with q := q},c.frame,c.closeRet⟩

def closeState (c : Call) (p : Mapping) (q : ConnClose.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : Machine, before (project c.a (view p t)) ∧ CloseSite c t ∧
    ConnClose.Inputs (c.inner q).a (view p t).read64 ∧
    (ConnClose.RISCV64.result (c.inner q) p t).2 (ConnClose.project (c.inner q).a (view p u)) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → (view p u).read8 x = (view p t).read8 x) ∧
    project c.a (view p u) = after

def CloseEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → CloseSite c t →
    initial c.a (view p s) (project c.a (view p t)) →
    (view p t).read64 (c.frame+16) = 7#64 → (view p t).read64 (c.frame+24) = word (offset c.a.q) →
    ConnClose.RISCV64.Entry (c.inner (request c.a.q)) p t ∧
    ∀ x, (c.inner (request c.a.q)).owned x → c.nested x ∨ c.a.writes x

structure CloseRun (c : Call) (p : Mapping) (t : Machine) (tr : ConnClose.RISCV64.Report) (u : Machine) : Prop where
  entry : ConnClose.RISCV64.Entry (c.inner (request c.a.q)) p t
  site : CloseSite c t
  ran : ConnClose.RISCV64.Execution (c.inner (request c.a.q)) p t tr u
  bound : ConnClose.RISCV64.Bounded (c.inner (request c.a.q)) tr


end Libp2p.MuxError.RISCV64
