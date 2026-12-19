import Models.QDialFailedRISCV64Reason
import Models.QDialFailedRISCV64Search
import Models.QDialFailedRISCV64Nested
import Models.QDialFailedRISCV64Events
import Requirements.QDialFailedRISCV64Closing
import Models.QDialFailedHistory
import Models.QDialFailedRISCV64Sites
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  search : SearchEnvironment c p s
  reason : active c.a.q → ReasonEnvironment c p s
  teardown : active c.a.q → TeardownEnvironment c p s
  release : active c.a.q → ReleaseEnvironment c p s

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (closeState c p ) (releaseState c p ) c.a.q (initial c.a (view p s))

abbrev Checkpoint := Machine × Machine
abbrev Nested := Checkpoint × Machine × ConnTeardown.RISCV64.Report × Machine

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

def PhaseRun (c : Call) (p : Mapping) (t : Machine) (log : Option Nested) (u : Machine) :=
  ∃ a d e b tr, Segment c.base c.caller t (phaseEvents c) a ∧
    Segment c.base c.caller a (translateEvents c) d ∧ ReasonRun c p d e ∧
    Segment c.base c.caller e (prepareEvents c) b ∧ TeardownRun c p b tr u ∧ log = some ((d,e),b,tr,u)

def RouteRun (c : Call) (p : Mapping) (t : Machine) (tr : Report) (u : Machine) :=
  if offset c.a.q = 0 ∨ masked c.a.q = 0 then t = u ∧ tr.teardown = none ∧ tr.release = none
  else if phase c.a.q ≠ 1 then
    Segment c.base c.caller t (phaseEvents c) u ∧ tr.teardown = none ∧ tr.release = none
  else ∃ a b, PhaseRun c p t tr.teardown a ∧
    Segment c.base c.caller a (freeEvents c) b ∧ ReleaseRun c p b u ∧ tr.release = some (b,u)

def Execution (c : Call) (p : Mapping) (s : Machine) (tr : Report) (u : Machine) :=
  ∃ a b, Segment c.base c.caller s (beginEvents c) tr.search.1 ∧
    SearchRun c p tr.search.1 tr.search.2 ∧ Segment c.base c.caller tr.search.2 (testEvents c) a ∧
    RouteRun c p a tr b ∧ Segment c.base c.caller b (restoreEvents c) u

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ Environment c p s

def Value (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some 0#64 ∧
  (result c p s).2 (project c.a (view p u))

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p s u ∧ ABI c p s u ∧ Same c p s u


end Libp2p.QDialFailed.RISCV64
