import Models.ConnCloseHistory
import Models.ConnCloseRISCV64Sites
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Call.inner (c : Call) (q : ConnTeardown.Request) : ConnTeardown.RISCV64.Call :=
  ⟨c.teardown,{c.a.teardown c.frame with q := q},c.frame,c.teardownRet⟩

def closeState (c : Call) (p : Mapping) (q : ConnTeardown.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : Machine, before (project c.a (view p t)) ∧ TeardownSite c t ∧
    ConnTeardown.Inputs (c.inner q).a (view p t).read64 ∧
    (ConnTeardown.RISCV64.result (c.inner q) p t).2 (ConnTeardown.project (c.inner q).a (view p u)) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → (view p u).read8 x = (view p t).read8 x) ∧
    project c.a (view p u) = after

def TeardownEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ t : Machine, Stable p s t → Same c p s t → TeardownSite c t →
    initial c.a (view p s) (project c.a (view p t)) →
    (view p t).read64 c.a.input = c.a.q.close.reason →
    (view p t).read64 (c.a.input+8) = word (ConnTeardown.conn c.a.q.close) →
    (view p t).read64 c.a.now = c.a.q.close.now →
    ConnTeardown.RISCV64.Entry (c.inner c.a.q.close) p t ∧
    ∀ x, (c.inner c.a.q.close).owned x → c.nested x ∨ c.a.writes x

structure TeardownRun (c : Call) (p : Mapping) (t : Machine) (tr : ConnTeardown.RISCV64.Report) (u : Machine) : Prop where
  entry : ConnTeardown.RISCV64.Entry (c.inner c.a.q.close) p t
  site : TeardownSite c t
  ran : ConnTeardown.RISCV64.Execution (c.inner c.a.q.close) p t tr u
  bound : ConnTeardown.RISCV64.Bounded (c.inner c.a.q.close) tr


end Libp2p.ConnClose.RISCV64
