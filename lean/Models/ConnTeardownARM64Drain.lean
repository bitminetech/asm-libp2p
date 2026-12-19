import Models.ConnTeardownHistory
import Models.ConnTeardownStreamData
import Models.ConnTeardownARM64Sites

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def killState (c : Call) (r : StreamKill.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ KillSite c t ∧
    StreamKill.Inputs t.mem.read64 c.a.state (c.frame+64) c.a.actions r ∧
    project c.a (StreamKill.ARM64.result c.kill t r) = after

def prior (c : Call) (s : State) (done : List StreamKill.Request) :=
  drain (killState c ) done (initial c.a s.mem)

def drained (c : Call) (s : State) := prior c s c.a.q.streams

structure StreamEnvironment (c : Call) (s : State) : Prop where
  fields : ∀ done r tail, c.a.q.streams = done ++ r :: tail → ∀ m,
    prior c s done (project c.a m) → StreamData c.a r m.read64 ∧ StreamRest c.a r m.read64
  empty : ∀ m, drained c s (project c.a m) → m.read64 (c.a.connection+1520) = -1
  entry : ∀ done r tail, c.a.q.streams = done ++ r :: tail → ∀ t : State,
    Same c s t.mem → t.status = .Running → KillSite c t → prior c s done (project c.a t.mem) →
    StreamKill.Valid r → StreamKill.Inputs t.mem.read64 c.a.state (c.frame+64) c.a.actions r →
    StreamKill.ARM64.CallBoundary c.kill t r ∧
    ∀ x, StreamKill.ARM64.owned t r x → c.nested x ∨ c.a.writes x

structure KillRun (c : Call) (r : StreamKill.Request) (t u : State) : Prop where
  entry : StreamKill.ARM64.CallBoundary c.kill t r
  site : KillSite c t
  ran : StreamKill.ARM64.Run c.kill t u r
  bound : ∃ records, StreamKill.ARM64.Traced c.kill t u r records ∧
    (StreamKill.ARM64.entry c.kill t r).length + (records.map StreamFree.ARM64.Record.cost).sum +
      (StreamKill.ARM64.exitPath c.kill t).length ≤ 2050 + 942*r.reset.nodes.length

def StreamsRun (c : Call) :
    List StreamKill.Request → State → State → List (State × State) → Prop
  | [], t, u, tr => Segment c.base t (readHeadEvents c ++ emptyEvents c) u ∧ tr = []
  | r::rs, t, u, tr =>
    ∃ a b d tail, Segment c.base t (prepareEvents c r ++ killCallEvents c) a ∧
      KillRun c r a b ∧ Segment c.base b (againEvents c) d ∧
      StreamsRun c rs d u tail ∧ tr = (a,b)::tail

end Libp2p.ConnTeardown.ARM64
