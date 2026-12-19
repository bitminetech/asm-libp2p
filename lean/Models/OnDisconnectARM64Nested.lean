import Models.OnDisconnectHistory
import Models.OnDisconnectARM64Sites

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def Call.inner (c : Call) (q : ConnClose.Request) : ConnClose.ARM64.Call :=
  ⟨c.close,⟨c.a.state,c.frame+40,c.a.actions,c.a.now,q⟩,c.frame,c.closeRet⟩

def closeState (c : Call) (q : ConnClose.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : State, before (project c.a t.mem) ∧ CloseSite c t ∧
    ConnClose.Inputs (c.inner q).a t.mem.read64 ∧
    (ConnClose.ARM64.result (c.inner q) t).2 (ConnClose.project (c.inner q).a u.mem) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → u.mem.read8 x = t.mem.read8 x) ∧
    project c.a u.mem = after

def CloseEnvironment (c : Call) (s : State) (before : States c.a) (r : Round) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → CloseSite c t →
    before (project c.a t.mem) →
    t.mem.read64 (c.frame+40) = 7#64 → t.mem.read64 (c.frame+48) = word (ConnClose.offset r.request) →
    ConnClose.ARM64.Entry (c.inner r.request) t ∧
    ∀ x, (c.inner r.request).owned x → c.nested x ∨ c.a.writes x

structure CloseRun (c : Call) (r : Round) (t : State) (tr : ConnClose.ARM64.Report) (u : State) : Prop where
  entry : ConnClose.ARM64.Entry (c.inner r.request) t
  site : CloseSite c t
  ran : ConnClose.ARM64.Execution (c.inner r.request) t tr u
  bound : ConnClose.ARM64.Bounded (c.inner r.request) tr


end Libp2p.OnDisconnect.ARM64
