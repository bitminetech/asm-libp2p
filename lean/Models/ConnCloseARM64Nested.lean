import Models.ConnCloseHistory
import Models.ConnCloseARM64Sites

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def Call.inner (c : Call) (q : ConnTeardown.Request) : ConnTeardown.ARM64.Call :=
  ⟨c.teardown,{c.a.teardown c.frame with q := q},c.frame,c.teardownRet⟩

def closeState (c : Call) (q : ConnTeardown.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : State, before (project c.a t.mem) ∧ TeardownSite c t ∧
    ConnTeardown.Inputs (c.inner q).a t.mem.read64 ∧
    (ConnTeardown.ARM64.result (c.inner q) t).2 (ConnTeardown.project (c.inner q).a u.mem) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → u.mem.read8 x = t.mem.read8 x) ∧
    project c.a u.mem = after

def TeardownEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → TeardownSite c t →
    initial c.a s.mem (project c.a t.mem) →
    t.mem.read64 c.a.input = c.a.q.close.reason →
    t.mem.read64 (c.a.input+8) = word (ConnTeardown.conn c.a.q.close) →
    t.mem.read64 c.a.now = c.a.q.close.now →
    ConnTeardown.ARM64.Entry (c.inner c.a.q.close) t ∧
    ∀ x, (c.inner c.a.q.close).owned x → c.nested x ∨ c.a.writes x

structure TeardownRun (c : Call) (t : State) (tr : ConnTeardown.ARM64.Report) (u : State) : Prop where
  entry : ConnTeardown.ARM64.Entry (c.inner c.a.q.close) t
  site : TeardownSite c t
  ran : ConnTeardown.ARM64.Execution (c.inner c.a.q.close) t tr u
  bound : ConnTeardown.ARM64.Bounded (c.inner c.a.q.close) tr


end Libp2p.ConnClose.ARM64
