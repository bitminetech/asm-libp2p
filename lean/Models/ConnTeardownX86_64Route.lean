import Models.ConnTeardownX86_64Drain
import Models.ConnTeardownX86_64Report
import Models.ConnTeardownX86_64Depart
import Models.ConnTeardownX86_64Free
import Models.ConnTeardownX86_64Restart
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def outcome (c : Call) (before : States c.a) :=
  if c.a.q.peer = -1 then dialOutcome c before
  else if c.a.q.primary ≠ word c.a.q.index then detached c before
  else if alternate c.a.q = 0 then downState c c.a.q.down (detached c before)
  else upState c c.a.q.up (handed c (detached c before))

def effects (c : Call) : Effects (States c.a) :=
  ⟨writeState c.a,killState c ,upState c ,downState c ,reservedState c.a,freeState c ⟩

def result (c : Call) (s : Cpu) :=
  reference (effects c ) c.a.state c.a.actions c.a.q (initial c.a (byteView s.mem))

structure Environment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  streams : StreamEnvironment rights c s
  peer : PeerEnvironment rights c s (drained c s)
  action : c.a.q.peer = -1 → report c.a.q.flags = true → ActionEnvironment rights c s (drained c s)
  depart : primary c.a.q → alternate c.a.q = 0 →
    DepartEnvironment rights c s (detached c (drained c s))
  restart : primary c.a.q → alternate c.a.q ≠ 0 →
    RestartEnvironment rights c s (detached c (drained c s))
  release : FreeEnvironment rights c s (outcome c (drained c s))

abbrev Checkpoint := (Cpu × Cpu)
abbrev RouteLog := List Checkpoint

def MatchedRun (rights : Rights) (c : Call) (t u : Cpu) (tr : RouteLog) :=
  ∃ a b d f, Segment rights c.base t (initiateEvents c) a ∧ SearchRun rights c a b ∧ tr = [(a,b),(d,f)] ∧
    if alternate c.a.q = 0 then
      Segment rights c.base b (selectEvents c ++ leaveEvents c) d ∧ DepartRun rights c d f ∧
        Segment rights c.base f (afterDownEvents c) u
    else
      Segment rights c.base b (selectEvents c ++ takeoverEvents c) d ∧ RestartRun rights c d f ∧
        Segment rights c.base f (afterUpEvents c) u

def RouteRun (rights : Rights) (c : Call) (t u : Cpu) (tr : RouteLog) :=
  ∃ a, Segment rights c.base t (testPeerEvents c) a ∧
    if c.a.q.peer = -1 then ∃ opt, DialRun rights c a u opt ∧ tr = opt.toList
    else ∃ b, Segment rights c.base a (lookupEvents c) b ∧
      if c.a.q.primary ≠ word c.a.q.index then Segment rights c.base b (secondaryEvents c) u ∧ tr = []
      else MatchedRun rights c b u tr

end Libp2p.ConnTeardown.X86_64
