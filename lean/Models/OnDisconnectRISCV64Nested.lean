import Models.OnDisconnectHistory
import Models.OnDisconnectRISCV64Sites
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Call.inner (c : Call) (q : ConnClose.Request) : ConnClose.RISCV64.Call :=
  ⟨c.close,⟨c.a.state,c.frame+40,c.a.actions,c.a.now,q⟩,c.frame,c.closeRet⟩

def closeState (c : Call) (p : Mapping) (q : ConnClose.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : Machine, before (project c.a (view p t)) ∧ CloseSite c t ∧
    ConnClose.Inputs (c.inner q).a (view p t).read64 ∧
    (ConnClose.RISCV64.result (c.inner q) p t).2 (ConnClose.project (c.inner q).a (view p u)) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → (view p u).read8 x = (view p t).read8 x) ∧
    project c.a (view p u) = after

def CloseEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) (r : Round) :=
  ∀ t : Machine, Stable p s t → Same c p s t → CloseSite c t →
    before (project c.a (view p t)) →
    (view p t).read64 (c.frame+40) = 7#64 → (view p t).read64 (c.frame+48) = word (ConnClose.offset r.request) →
    ConnClose.RISCV64.Entry (c.inner r.request) p t ∧
    ∀ x, (c.inner r.request).owned x → c.nested x ∨ c.a.writes x

structure CloseRun (c : Call) (p : Mapping) (r : Round) (t : Machine) (tr : ConnClose.RISCV64.Report) (u : Machine) : Prop where
  entry : ConnClose.RISCV64.Entry (c.inner r.request) p t
  site : CloseSite c t
  ran : ConnClose.RISCV64.Execution (c.inner r.request) p t tr u
  bound : ConnClose.RISCV64.Bounded (c.inner r.request) tr


end Libp2p.OnDisconnect.RISCV64
