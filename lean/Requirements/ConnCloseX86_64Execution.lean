import Models.ConnCloseX86_64Send
import Models.ConnCloseX86_64Handle
import Models.ConnCloseX86_64Nested
import Models.ConnCloseX86_64Events
import Requirements.ConnCloseX86_64Closing
import Models.ConnCloseHistory
import Models.ConnCloseX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


structure Environment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  teardown : active c.a.q → TeardownEnvironment rights c s
  record : active c.a.q → ∀ m, drained c s (project c.a m) →
    m.read64 (c.a.input+8) = word (offset c.a.q) ∧ m.read64 c.a.connection = c.a.q.header
  handle : active c.a.q → HandleEnvironment c s
  send : active c.a.q → SendEnvironment rights c s

def result (c : Call) (s : Cpu) :=
  reference (closeState c ) (fun w before => writeState c.a before c.a.connection w)
    (sendState c ) c.a.q (initial c.a (byteView s.mem))

abbrev Checkpoint := Cpu × Cpu

structure Calls where
  teardown : Cpu × ConnTeardown.X86_64.Report × Cpu
  handle : Checkpoint
  send : Checkpoint

abbrev Report := Option Calls

def beginEvents (c : Call) := leadEvents c ++ selectEvents c ++ skipPhaseEvents c
def markEventsAll (c : Call) := getSlotEvents c ++ readGenEvents c ++ sevenEvents c ++
  prepareMarkEvents c ++ markEvents c ++ makeHandleCallEvents c
def notifyEvents (c : Call) := notifyArgsEvents c ++ sendCallEvents c

def ActiveRun (rights : Rights) (c : Call) (t : Cpu) (log : Calls) (u : Cpu) :=
  Segment rights c.base t (teardownCallEvents c) log.teardown.1 ∧
  TeardownRun rights c log.teardown.1 log.teardown.2.1 log.teardown.2.2 ∧
  Segment rights c.base log.teardown.2.2 (markEventsAll c) log.handle.1 ∧
  HandleRun c log.handle.1 log.handle.2 ∧
  Segment rights c.base log.handle.2 (notifyEvents c) log.send.1 ∧
  SendRun rights c log.send.1 u ∧ log.send.2 = u

def RouteRun (rights : Rights) (c : Call) (t : Cpu) (tr : Report) (u : Cpu) :=
  if active c.a.q then ∃ log, tr = some log ∧ ActiveRun rights c t log u
  else tr = none ∧ t = u

def Execution (rights : Rights) (c : Call) (s : Cpu) (tr : Report) (u : Cpu) :=
  ∃ a b, Segment rights c.base s (beginEvents c) a ∧ RouteRun rights c a tr b ∧ Segment rights c.base b (restoreEvents c) u

def Entry (rights : Rights) (c : Call) (s : Cpu) := Boundary rights c s ∧ Environment rights c s

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = 0 ∧
  (result c s).2 (project c.a (byteView u.mem))

def Good (c : Call) (s u : Cpu) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.ConnClose.X86_64
