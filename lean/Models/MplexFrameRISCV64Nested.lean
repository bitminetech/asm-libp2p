import Models.MplexFrameHistory
import Models.MplexFrameRISCV64Sites
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Call.inner (c : Call) (q : MuxError.Request) : MuxError.RISCV64.Call :=
  ⟨c.fail,⟨c.a.state,c.a.input,c.a.actions,c.a.now,q⟩,c.frame,c.failRet⟩

def failState (c : Call) (p : Mapping) (q : MuxError.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : Machine, before (project c.a (view p t)) ∧ FailSite c t ∧
    MuxError.Inputs (c.inner q).a (view p t).read64 ∧
    (MuxError.RISCV64.result (c.inner q) p t).2 (MuxError.project (c.inner q).a (view p u)) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → (view p u).read8 x = (view p t).read8 x) ∧
    project c.a (view p u) = after

def FailEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) :=
  ∀ t : Machine, Stable p s t → Same c p s t → FailSite c t →
    before (project c.a (view p t)) →
    (view p t).read64 c.a.input = word (MuxError.offset c.a.q.error) →
    MuxError.RISCV64.Entry (c.inner c.a.q.error) p t ∧
    ∀ x, (c.inner c.a.q.error).owned x → c.nested x ∨ c.a.writes x

structure FailRun (c : Call) (p : Mapping) (t : Machine) (tr : MuxError.RISCV64.Report) (u : Machine) : Prop where
  entry : MuxError.RISCV64.Entry (c.inner c.a.q.error) p t
  site : FailSite c t
  ran : MuxError.RISCV64.Execution (c.inner c.a.q.error) p t tr u
  bound : MuxError.RISCV64.Bounded (c.inner c.a.q.error) tr


end Libp2p.MplexFrame.RISCV64
