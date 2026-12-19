import Models.ConnTeardownARM64Drain
import Models.ConnTeardownARM64Report
import Models.ConnTeardownARM64Depart
import Models.ConnTeardownARM64Free
import Models.ConnTeardownARM64Restart

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def outcome (c : Call) (before : States c.a) :=
  if c.a.q.peer = -1 then dialOutcome c before
  else if c.a.q.primary ≠ word c.a.q.index then detached c before
  else if alternate c.a.q = 0 then downState c c.a.q.down (detached c before)
  else upState c c.a.q.up (handed c (detached c before))

def effects (c : Call) : Effects (States c.a) :=
  ⟨writeState c.a,killState c ,upState c ,downState c ,reservedState c.a,freeState c ⟩

def result (c : Call) (s : State) :=
  reference (effects c ) c.a.state c.a.actions c.a.q (initial c.a s.mem)

structure Environment (c : Call) (s : State) : Prop where
  streams : StreamEnvironment c s
  peer : PeerEnvironment c s (drained c s)
  action : c.a.q.peer = -1 → report c.a.q.flags = true → ActionEnvironment c s (drained c s)
  depart : primary c.a.q → alternate c.a.q = 0 →
    DepartEnvironment c s (detached c (drained c s))
  restart : primary c.a.q → alternate c.a.q ≠ 0 →
    RestartEnvironment c s (detached c (drained c s))
  release : FreeEnvironment c s (outcome c (drained c s))

abbrev Checkpoint := (State × State)
abbrev RouteLog := List Checkpoint

def MatchedRun (c : Call) (t u : State) (tr : RouteLog) :=
  ∃ a b d f, Segment c.base t (initiateEvents c) a ∧ SearchRun c a b ∧ tr = [(a,b),(d,f)] ∧
    if alternate c.a.q = 0 then
      Segment c.base b (selectEvents c ++ leaveEvents c) d ∧ DepartRun c d f ∧
        Segment c.base f (afterDownEvents c) u
    else
      Segment c.base b (selectEvents c ++ takeoverEvents c) d ∧ RestartRun c d f ∧
        Segment c.base f (afterUpEvents c) u

def RouteRun (c : Call) (t u : State) (tr : RouteLog) :=
  ∃ a, Segment c.base t (testPeerEvents c) a ∧
    if c.a.q.peer = -1 then ∃ opt, DialRun c a u opt ∧ tr = opt.toList
    else ∃ b, Segment c.base a (lookupEvents c) b ∧
      if c.a.q.primary ≠ word c.a.q.index then Segment c.base b (secondaryEvents c) u ∧ tr = []
      else MatchedRun c b u tr

end Libp2p.ConnTeardown.ARM64
