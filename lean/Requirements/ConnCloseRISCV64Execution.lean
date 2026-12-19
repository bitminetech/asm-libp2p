import Models.ConnCloseRISCV64Send
import Models.ConnCloseRISCV64Handle
import Models.ConnCloseRISCV64Nested
import Models.ConnCloseRISCV64Events
import Requirements.ConnCloseRISCV64Closing
import Models.ConnCloseHistory
import Models.ConnCloseRISCV64Sites
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  teardown : active c.a.q → TeardownEnvironment c p s
  record : active c.a.q → ∀ m, drained c p s (project c.a m) →
    m.read64 (c.a.input+8) = word (offset c.a.q) ∧ m.read64 c.a.connection = c.a.q.header
  handle : active c.a.q → HandleEnvironment c p s
  send : active c.a.q → SendEnvironment c p s

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (closeState c p ) (fun w before => writeState c.a before c.a.connection w)
    (sendState c p ) c.a.q (initial c.a (view p s))

abbrev Checkpoint := Machine × Machine

structure Calls where
  teardown : Machine × ConnTeardown.RISCV64.Report × Machine
  handle : Checkpoint
  send : Checkpoint

abbrev Report := Option Calls

def beginEvents (c : Call) := leadEvents c ++ selectEvents c ++ skipPhaseEvents c
def markEventsAll (c : Call) := getSlotEvents c ++ readGenEvents c ++ sevenEvents c ++
  prepareMarkEvents c ++ markEvents c ++ makeHandleCallEvents c
def notifyEvents (c : Call) := notifyArgsEvents c ++ sendCallEvents c

def ActiveRun (c : Call) (p : Mapping) (t : Machine) (log : Calls) (u : Machine) :=
  Segment c.base c.caller t (teardownCallEvents c) log.teardown.1 ∧
  TeardownRun c p log.teardown.1 log.teardown.2.1 log.teardown.2.2 ∧
  Segment c.base c.caller log.teardown.2.2 (markEventsAll c) log.handle.1 ∧
  HandleRun c p log.handle.1 log.handle.2 ∧
  Segment c.base c.caller log.handle.2 (notifyEvents c) log.send.1 ∧
  SendRun c p log.send.1 u ∧ log.send.2 = u

def RouteRun (c : Call) (p : Mapping) (t : Machine) (tr : Report) (u : Machine) :=
  if active c.a.q then ∃ log, tr = some log ∧ ActiveRun c p t log u
  else tr = none ∧ t = u

def Execution (c : Call) (p : Mapping) (s : Machine) (tr : Report) (u : Machine) :=
  ∃ a b, Segment c.base c.caller s (beginEvents c) a ∧ RouteRun c p a tr b ∧ Segment c.base c.caller b (restoreEvents c) u

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ Environment c p s

def Value (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some 0#64 ∧
  (result c p s).2 (project c.a (view p u))

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p s u ∧ ABI c p s u ∧ Same c p s u


end Libp2p.ConnClose.RISCV64
