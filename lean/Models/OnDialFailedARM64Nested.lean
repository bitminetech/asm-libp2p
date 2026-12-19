import Models.OnDialFailedHistory
import Models.OnDialFailedARM64Sites

namespace Libp2p.OnDialFailed.ARM64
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
    t.mem.read64 (c.frame+40) = c.a.q.close.reason →
    t.mem.read64 (c.frame+48) = word (ConnTeardown.conn c.a.q.close) →
    t.mem.read64 c.a.now = c.a.q.close.now →
    ConnTeardown.ARM64.Entry (c.inner c.a.q.close) t ∧
    ∀ x, (c.inner c.a.q.close).owned x → c.nested x ∨ c.a.writes x

structure TeardownRun (c : Call) (t : State) (tr : ConnTeardown.ARM64.Report) (u : State) : Prop where
  entry : ConnTeardown.ARM64.Entry (c.inner c.a.q.close) t
  site : TeardownSite c t
  ran : ConnTeardown.ARM64.Execution (c.inner c.a.q.close) t tr u
  bound : ConnTeardown.ARM64.Bounded (c.inner c.a.q.close) tr

def releaseState (c : Call) (q : ConnFree.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ ReleaseSite c t ∧
    ConnFree.Inputs t.mem.read64 c.a.state (c.frame+48) q ∧
    project c.a (ConnFree.ARM64.result t q) = after

def ready (c : Call) (s : State) :=
  if phase c.a.q = 7 then initial c.a s.mem
  else closeState c c.a.q.close (initial c.a s.mem)

structure ReleaseEnvironment (c : Call) (s : State) : Prop where
  fields : ∀ m, ready c s (project c.a m) →
    m.read64 (ConnFree.record c.a.state c.a.q.free+128) = c.a.q.free.heap.offset ∧
    m.read64 (c.a.state+1584) = word c.a.q.free.live ∧
    HeapFree.Holds m.read64 c.a.state (HeapFree.inputFields c.a.q.free.heap)
  entry : ∀ t : State, Same c s t.mem → t.status = .Running → ReleaseSite c t → ready c s (project c.a t.mem) →
    ConnFree.Valid c.a.q.free → ConnFree.Inputs t.mem.read64 c.a.state (c.frame+48) c.a.q.free →
    ConnFree.ARM64.CallBoundary c.release t c.a.q.free ∧
    ∀ x, ConnFree.ARM64.owned t c.a.q.free x → c.nested x ∨ c.a.writes x

structure ReleaseRun (c : Call) (t u : State) : Prop where
  entry : ConnFree.ARM64.CallBoundary c.release t c.a.q.free
  site : ReleaseSite c t
  ran : ConnFree.ARM64.Run c.release t u c.a.q.free
  bound : (ConnFree.ARM64.events c.release t c.a.q.free).length ≤ 937


end Libp2p.OnDialFailed.ARM64
