import Models.MuxErrorHistory
import Models.MuxErrorARM64Sites

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def Call.inner (c : Call) (q : ConnClose.Request) : ConnClose.ARM64.Call :=
  ⟨c.close,{c.a.close c.frame with q := q},c.frame,c.closeRet⟩

def closeState (c : Call) (q : ConnClose.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t u : State, before (project c.a t.mem) ∧ CloseSite c t ∧
    ConnClose.Inputs (c.inner q).a t.mem.read64 ∧
    (ConnClose.ARM64.result (c.inner q) t).2 (ConnClose.project (c.inner q).a u.mem) ∧
    (∀ x, c.a.data x → ¬c.a.writes x → u.mem.read8 x = t.mem.read8 x) ∧
    project c.a u.mem = after

def CloseEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → CloseSite c t →
    initial c.a s.mem (project c.a t.mem) →
    t.mem.read64 (c.frame+16) = 7#64 → t.mem.read64 (c.frame+24) = word (offset c.a.q) →
    ConnClose.ARM64.Entry (c.inner (request c.a.q)) t ∧
    ∀ x, (c.inner (request c.a.q)).owned x → c.nested x ∨ c.a.writes x

structure CloseRun (c : Call) (t : State) (tr : ConnClose.ARM64.Report) (u : State) : Prop where
  entry : ConnClose.ARM64.Entry (c.inner (request c.a.q)) t
  site : CloseSite c t
  ran : ConnClose.ARM64.Execution (c.inner (request c.a.q)) t tr u
  bound : ConnClose.ARM64.Bounded (c.inner (request c.a.q)) tr


end Libp2p.MuxError.ARM64
