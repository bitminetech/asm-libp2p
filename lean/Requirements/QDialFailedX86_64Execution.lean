import Models.QDialFailedX86_64Reason
import Models.QDialFailedX86_64Search
import Models.QDialFailedX86_64Nested
import Models.QDialFailedX86_64Events
import Requirements.QDialFailedX86_64Closing
import Models.QDialFailedHistory
import Models.QDialFailedX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


structure Environment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  search : SearchEnvironment c s
  reason : active c.a.q → ReasonEnvironment c s
  teardown : active c.a.q → TeardownEnvironment rights c s
  release : active c.a.q → ReleaseEnvironment rights c s

def result (c : Call) (s : Cpu) :=
  reference (closeState c ) (releaseState c ) c.a.q (initial c.a (byteView s.mem))

abbrev Checkpoint := Cpu × Cpu
abbrev Nested := Checkpoint × Cpu × ConnTeardown.X86_64.Report × Cpu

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

def PhaseRun (rights : Rights) (c : Call) (t : Cpu) (log : Option Nested) (u : Cpu) :=
  ∃ a d e b tr, Segment rights c.base t (phaseEvents c) a ∧
    Segment rights c.base a (translateEvents c) d ∧ ReasonRun c d e ∧
    Segment rights c.base e (prepareEvents c) b ∧ TeardownRun rights c b tr u ∧ log = some ((d,e),b,tr,u)

def RouteRun (rights : Rights) (c : Call) (t : Cpu) (tr : Report) (u : Cpu) :=
  if offset c.a.q = 0 ∨ masked c.a.q = 0 then t = u ∧ tr.teardown = none ∧ tr.release = none
  else if phase c.a.q ≠ 1 then
    Segment rights c.base t (phaseEvents c) u ∧ tr.teardown = none ∧ tr.release = none
  else ∃ a b, PhaseRun rights c t tr.teardown a ∧
    Segment rights c.base a (freeEvents c) b ∧ ReleaseRun rights c b u ∧ tr.release = some (b,u)

def Execution (rights : Rights) (c : Call) (s : Cpu) (tr : Report) (u : Cpu) :=
  ∃ a b, Segment rights c.base s (beginEvents c) tr.search.1 ∧
    SearchRun c tr.search.1 tr.search.2 ∧ Segment rights c.base tr.search.2 (testEvents c) a ∧
    RouteRun rights c a tr b ∧ Segment rights c.base b (restoreEvents c) u

def Entry (rights : Rights) (c : Call) (s : Cpu) := Boundary rights c s ∧ Environment rights c s

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = 0 ∧
  (result c s).2 (project c.a (byteView u.mem))

def Good (c : Call) (s u : Cpu) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.QDialFailed.X86_64
