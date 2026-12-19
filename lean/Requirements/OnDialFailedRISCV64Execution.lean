import Models.OnDialFailedRISCV64Search
import Models.OnDialFailedRISCV64Nested
import Models.OnDialFailedRISCV64Events
import Requirements.OnDialFailedRISCV64Closing
import Models.OnDialFailedHistory
import Models.OnDialFailedRISCV64Sites
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  search : SearchEnvironment c p s
  teardown : active c.a.q → TeardownEnvironment c p s
  release : offset c.a.q ≠ 0 → masked c.a.q = 0 → (phase c.a.q = 7 ∨ phase c.a.q = 1) → ReleaseEnvironment c p s

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (closeState c p ) (releaseState c p ) c.a.q (initial c.a (view p s))

abbrev Checkpoint := Machine × Machine
abbrev Nested := Machine × ConnTeardown.RISCV64.Report × Machine

structure Report where
  search : Checkpoint
  teardown : Option Nested
  release : Option Checkpoint

def beginEvents (c : Call) := leadEvents c ++ searchArgsEvents c ++ searchCallEvents c
def firstEvents (c : Call) := loadOffsetEvents c ++ missEvents c
def transportEventsAll (c : Call) := connectionEvents c ++ flagWordEvents c ++ transportEvents c
def testEvents (c : Call) := if offset c.a.q = 0 then firstEvents c else firstEvents c ++ transportEventsAll c
def phaseEvents (c : Call) := headerEvents c ++ closingEvents c
def prepareEvents (c : Call) := inactiveEvents c ++ (teardownArgsEvents c ++ teardownCallEvents c)
def freeEvents (c : Call) := releaseArgsEvents c ++ releaseCallEvents c

def PhaseRun (c : Call) (p : Mapping) (t : Machine) (log : Option Nested) (u : Machine) :=
  if phase c.a.q = 7 then Segment c.base c.caller t (phaseEvents c) u ∧ log = none
  else ∃ a b tr, Segment c.base c.caller t (phaseEvents c) a ∧
    Segment c.base c.caller a (prepareEvents c) b ∧ TeardownRun c p b tr u ∧ log = some (b,tr,u)

def RouteRun (c : Call) (p : Mapping) (t : Machine) (tr : Report) (u : Machine) :=
  if offset c.a.q = 0 ∨ masked c.a.q ≠ 0 then t = u ∧ tr.teardown = none ∧ tr.release = none
  else if phase c.a.q ≠ 7 ∧ phase c.a.q ≠ 1 then
    Segment c.base c.caller t (phaseEvents c ++ inactiveEvents c) u ∧ tr.teardown = none ∧ tr.release = none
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


end Libp2p.OnDialFailed.RISCV64
