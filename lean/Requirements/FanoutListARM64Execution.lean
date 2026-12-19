import Requirements.FanoutListARM64Closing

namespace Libp2p.FanoutList.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure Checkpoints where
  entered : State
  collect : State
  collected : State
  draw : State
  drawn : State
  start : State
  done : State
  ready : State
  report : State
  reported : State

def Placed (c : Call) (t : State) :=
  t.readReg64 .x0 = c.a.peers ∧
  t.readReg64 .x1 = c.a.column ∧
  t.readReg64 .x2 = c.a.transfer ∧
  t.readReg64 .x3 = c.a.list

def Fill (c : Call) (d : Checkpoints) :=
  if c.a.q.previous = 0 then
    Segment c.base d.entered (chooseEvents c) d.collect ∧
    ScanRun c (c.base+56) (initial c.a.q) d.collect d.collected ∧
    Segment c.base d.collected (setupEvents c) d.draw ∧
    DrawRun c d.draw d.drawn ∧
    Segment c.base d.drawn (drawEvents c) d.start ∧
    Segment c.base d.start (walkEvents c (limit c.a.q)) d.done ∧
    Segment c.base d.done (stopEvents c) d.ready
  else d.ready = d.entered

def Execution (c : Call) (s : State) (d : Checkpoints) (u : State) :=
  Segment c.base s (leadEvents c) d.entered ∧ Fill c d ∧
  Segment c.base d.ready (publishEvents c) d.report ∧
  ScanRun c (c.base+188) (finalScan c.a.q) d.report d.reported ∧
  Segment c.base d.reported (restoreEvents c) u

def Nested (c : Call) (d : Checkpoints) :=
  Placed c d.report ∧ (c.a.q.previous = 0 → Placed c d.collect)

def Value (c : Call) (u : State) := u.readReg64 .x0 = 0 ∧
  Output c.a u.mem.read64 u.mem.read32

def Good (c : Call) (s : State) (d : Checkpoints) (u : State) :=
  Value c u ∧ ABI s u ∧ Same c s u.mem ∧ Nested c d

end Libp2p.FanoutList.ARM64
