import Models.ConnCloseARM64Send
import Models.ConnCloseARM64Handle
import Models.ConnCloseARM64Nested
import Models.ConnCloseARM64Events
import Requirements.ConnCloseARM64Closing
import Models.ConnCloseHistory
import Models.ConnCloseARM64Sites

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


structure Environment (c : Call) (s : State) : Prop where
  teardown : active c.a.q → TeardownEnvironment c s
  record : active c.a.q → ∀ m, drained c s (project c.a m) →
    m.read64 (c.a.input+8) = word (offset c.a.q) ∧ m.read64 c.a.connection = c.a.q.header
  handle : active c.a.q → HandleEnvironment c s
  send : active c.a.q → SendEnvironment c s

def result (c : Call) (s : State) :=
  reference (closeState c ) (fun w before => writeState c.a before c.a.connection w)
    (sendState c ) c.a.q (initial c.a s.mem)

abbrev Checkpoint := State × State

structure Calls where
  teardown : State × ConnTeardown.ARM64.Report × State
  handle : Checkpoint
  send : Checkpoint

abbrev Report := Option Calls

def beginEvents (c : Call) := leadEvents c ++ selectEvents c ++ skipPhaseEvents c
def markEventsAll (c : Call) := getSlotEvents c ++ readGenEvents c ++ sevenEvents c ++
  prepareMarkEvents c ++ markEvents c ++ makeHandleCallEvents c
def notifyEvents (c : Call) := notifyArgsEvents c ++ sendCallEvents c

def ActiveRun (c : Call) (t : State) (log : Calls) (u : State) :=
  Segment c.base t (teardownCallEvents c) log.teardown.1 ∧
  TeardownRun c log.teardown.1 log.teardown.2.1 log.teardown.2.2 ∧
  Segment c.base log.teardown.2.2 (markEventsAll c) log.handle.1 ∧
  HandleRun c log.handle.1 log.handle.2 ∧
  Segment c.base log.handle.2 (notifyEvents c) log.send.1 ∧
  SendRun c log.send.1 u ∧ log.send.2 = u

def RouteRun (c : Call) (t : State) (tr : Report) (u : State) :=
  if active c.a.q then ∃ log, tr = some log ∧ ActiveRun c t log u
  else tr = none ∧ t = u

def Execution (c : Call) (s : State) (tr : Report) (u : State) :=
  ∃ a b, Segment c.base s (beginEvents c) a ∧ RouteRun c a tr b ∧ Segment c.base b (restoreEvents c) u

def Entry (c : Call) (s : State) := Boundary c s ∧ Environment c s

def Value (c : Call) (s u : State) :=
  u.readReg64 .x0 = 0 ∧
  (result c s).2 (project c.a u.mem)

def Good (c : Call) (s u : State) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.ConnClose.ARM64
