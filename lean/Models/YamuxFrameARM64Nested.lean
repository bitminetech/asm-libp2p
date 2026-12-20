import Models.YamuxFrameHistory
import Models.YamuxFrameARM64Sites

namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def Call.inner (c : Call) (q : MuxError.Request) : MuxError.ARM64.Call :=
  ⟨c.fail,⟨c.a.state,c.a.input,c.a.actions,c.a.now,q⟩,c.frame,c.failRet⟩

def failState (c : Call) (q : MuxError.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : State, before (project c.a t.mem) ∧ FailSite c t ∧
    MuxError.Inputs (c.inner q).a t.mem.read64 ∧
    (MuxError.ARM64.result (c.inner q) t).2 (MuxError.project (c.inner q).a u.mem) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → u.mem.read8 x = t.mem.read8 x) ∧
    project c.a u.mem = after

def FailEnvironment (c : Call) (s : State) (before : States c.a) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → FailSite c t →
    before (project c.a t.mem) →
    t.mem.read64 c.a.input = word (MuxError.offset c.a.q.error) →
    MuxError.ARM64.Entry (c.inner c.a.q.error) t ∧
    ∀ x, (c.inner c.a.q.error).owned x → c.nested x ∨ c.a.writes x

structure FailRun (c : Call) (t : State) (tr : MuxError.ARM64.Report) (u : State) : Prop where
  entry : MuxError.ARM64.Entry (c.inner c.a.q.error) t
  site : FailSite c t
  ran : MuxError.ARM64.Execution (c.inner c.a.q.error) t tr u
  bound : MuxError.ARM64.Bounded (c.inner c.a.q.error) tr


end Libp2p.YamuxFrame.ARM64
