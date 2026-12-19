import Models.ConnTeardownRISCV64Drain
import Models.ConnTeardownRISCV64Report
import Models.ConnTeardownRISCV64Depart
import Models.ConnTeardownRISCV64Free
import Models.ConnTeardownRISCV64Restart
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def outcome (c : Call) (p : Mapping) (before : States c.a) :=
  if c.a.q.peer = -1 then dialOutcome c before
  else if c.a.q.primary ≠ word c.a.q.index then detached c before
  else if alternate c.a.q = 0 then downState c p c.a.q.down (detached c before)
  else upState c p c.a.q.up (handed c (detached c before))

def effects (c : Call) (p : Mapping) : Effects (States c.a) :=
  ⟨writeState c.a,killState c p ,upState c p ,downState c p ,reservedState c.a,freeState c p ⟩

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (effects c p ) c.a.state c.a.actions c.a.q (initial c.a (view p s))

structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  streams : StreamEnvironment c p s
  peer : PeerEnvironment c p s (drained c p s)
  action : c.a.q.peer = -1 → report c.a.q.flags = true → ActionEnvironment c p s (drained c p s)
  depart : primary c.a.q → alternate c.a.q = 0 →
    DepartEnvironment c p s (detached c (drained c p s))
  restart : primary c.a.q → alternate c.a.q ≠ 0 →
    RestartEnvironment c p s (detached c (drained c p s))
  release : FreeEnvironment c p s (outcome c p (drained c p s))

abbrev Checkpoint := (Machine × Machine)
abbrev RouteLog := List Checkpoint

def MatchedRun (c : Call) (p : Mapping) (t u : Machine) (tr : RouteLog) :=
  ∃ a b d f, Segment c.base c.caller t (initiateEvents c) a ∧ SearchRun c p a b ∧ tr = [(a,b),(d,f)] ∧
    if alternate c.a.q = 0 then
      Segment c.base c.caller b (selectEvents c ++ leaveEvents c) d ∧ DepartRun c p d f ∧
        Segment c.base c.caller f (afterDownEvents c) u
    else
      Segment c.base c.caller b (selectEvents c ++ takeoverEvents c) d ∧ RestartRun c p d f ∧
        Segment c.base c.caller f (afterUpEvents c) u

def RouteRun (c : Call) (p : Mapping) (t u : Machine) (tr : RouteLog) :=
  ∃ a, Segment c.base c.caller t (testPeerEvents c) a ∧
    if c.a.q.peer = -1 then ∃ opt, DialRun c p a u opt ∧ tr = opt.toList
    else ∃ b, Segment c.base c.caller a (lookupEvents c) b ∧
      if c.a.q.primary ≠ word c.a.q.index then Segment c.base c.caller b (secondaryEvents c) u ∧ tr = []
      else MatchedRun c p b u tr

end Libp2p.ConnTeardown.RISCV64
