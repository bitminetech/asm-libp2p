import Models.OnDialFailedHistory
import Models.OnDialFailedRISCV64Sites
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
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
    (view p t).read64 (c.frame+40) = c.a.q.close.reason →
    (view p t).read64 (c.frame+48) = word (ConnTeardown.conn c.a.q.close) →
    (view p t).read64 c.a.now = c.a.q.close.now →
    ConnTeardown.RISCV64.Entry (c.inner c.a.q.close) p t ∧
    ∀ x, (c.inner c.a.q.close).owned x → c.nested x ∨ c.a.writes x

structure TeardownRun (c : Call) (p : Mapping) (t : Machine) (tr : ConnTeardown.RISCV64.Report) (u : Machine) : Prop where
  entry : ConnTeardown.RISCV64.Entry (c.inner c.a.q.close) p t
  site : TeardownSite c t
  ran : ConnTeardown.RISCV64.Execution (c.inner c.a.q.close) p t tr u
  bound : ConnTeardown.RISCV64.Bounded (c.inner c.a.q.close) tr


def Call.drop (c : Call) (q : ConnFree.Request) : ConnFree.RISCV64.Call :=
  ⟨c.release,c.a.state,c.frame+48,c.frame,c.releaseRet,q⟩

def releaseState (c : Call) (p : Mapping) (q : ConnFree.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ ReleaseSite c t ∧
    ConnFree.Inputs (view p t).read64 c.a.state (c.frame+48) q ∧
    project c.a (view p (ConnFree.RISCV64.result (c.drop q) p t)) = after

def ready (c : Call) (p : Mapping) (s : Machine) :=
  if phase c.a.q = 7 then initial c.a (view p s)
  else closeState c p c.a.q.close (initial c.a (view p s))

structure ReleaseEnvironment (c : Call) (p : Mapping) (s : Machine) : Prop where
  fields : ∀ m, ready c p s (project c.a m) →
    m.read64 (ConnFree.record c.a.state c.a.q.free+128) = c.a.q.free.heap.offset ∧
    m.read64 (c.a.state+1584) = word c.a.q.free.live ∧
    HeapFree.Holds m.read64 c.a.state (HeapFree.inputFields c.a.q.free.heap)
  entry : ∀ t : Machine, Stable p s t → Same c p s t → ReleaseSite c t → ready c p s (project c.a (view p t)) →
    ConnFree.Valid c.a.q.free → ConnFree.Inputs (view p t).read64 c.a.state (c.frame+48) c.a.q.free →
    ConnFree.RISCV64.Boundary (c.drop c.a.q.free) p t ∧
    ∀ x, (c.drop c.a.q.free).owned x → c.nested x ∨ c.a.writes x

structure ReleaseRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : ConnFree.RISCV64.Boundary (c.drop c.a.q.free) p t
  site : ReleaseSite c t
  ran : ConnFree.RISCV64.Run (c.drop c.a.q.free) p t u
  bound : (ConnFree.RISCV64.events (c.drop c.a.q.free)).length ≤ 946


end Libp2p.OnDialFailed.RISCV64
