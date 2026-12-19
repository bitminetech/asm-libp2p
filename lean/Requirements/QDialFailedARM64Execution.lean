import Models.QDialFailedARM64Reason
import Models.QDialFailedARM64Search
import Models.QDialFailedARM64Nested
import Models.QDialFailedARM64Events
import Requirements.QDialFailedARM64Closing
import Models.QDialFailedHistory
import Models.QDialFailedARM64Sites

namespace Libp2p.QDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


structure Environment (c : Call) (s : State) : Prop where
  search : SearchEnvironment c s
  reason : active c.a.q → ReasonEnvironment c s
  teardown : active c.a.q → TeardownEnvironment c s
  release : active c.a.q → ReleaseEnvironment c s

def result (c : Call) (s : State) :=
  reference (closeState c ) (releaseState c ) c.a.q (initial c.a s.mem)

abbrev Checkpoint := State × State
abbrev Nested := Checkpoint × State × ConnTeardown.ARM64.Report × State

structure Report where
  search : Checkpoint
  teardown : Option Nested
  release : Option Checkpoint

def beginEvents (c : Call) := leadEvents c ++ searchArgsEvents c ++ searchCallEvents c
def firstEvents (c : Call) := loadOffsetEvents c ++ missEvents c
def transportEventsAll (c : Call) := connectionEvents c ++ flagWordEvents c ++ transportEvents c
def testEvents (c : Call) := if offset c.a.q = 0 then firstEvents c else firstEvents c ++ transportEventsAll c
def phaseEvents (c : Call) := headerEvents c ++ inactiveEvents c

def translateEvents (c : Call) := reasonArgsEvents c ++ reasonCallEvents c
def prepareEvents (c : Call) := teardownArgsEvents c ++ teardownCallEvents c
def freeEvents (c : Call) := releaseArgsEvents c ++ releaseCallEvents c

def PhaseRun (c : Call) (t : State) (log : Option Nested) (u : State) :=
  ∃ a d e b tr, Segment c.base t (phaseEvents c) a ∧
    Segment c.base a (translateEvents c) d ∧ ReasonRun c d e ∧
    Segment c.base e (prepareEvents c) b ∧ TeardownRun c b tr u ∧ log = some ((d,e),b,tr,u)

def RouteRun (c : Call) (t : State) (tr : Report) (u : State) :=
  if offset c.a.q = 0 ∨ masked c.a.q = 0 then t = u ∧ tr.teardown = none ∧ tr.release = none
  else if phase c.a.q ≠ 1 then
    Segment c.base t (phaseEvents c) u ∧ tr.teardown = none ∧ tr.release = none
  else ∃ a b, PhaseRun c t tr.teardown a ∧
    Segment c.base a (freeEvents c) b ∧ ReleaseRun c b u ∧ tr.release = some (b,u)

def Execution (c : Call) (s : State) (tr : Report) (u : State) :=
  ∃ a b, Segment c.base s (beginEvents c) tr.search.1 ∧
    SearchRun c tr.search.1 tr.search.2 ∧ Segment c.base tr.search.2 (testEvents c) a ∧
    RouteRun c a tr b ∧ Segment c.base b (restoreEvents c) u

def Entry (c : Call) (s : State) := Boundary c s ∧ Environment c s

def Value (c : Call) (s u : State) :=
  u.readReg64 .x0 = 0 ∧
  (result c s).2 (project c.a u.mem)

def Good (c : Call) (s u : State) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.QDialFailed.ARM64
