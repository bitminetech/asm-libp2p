import Requirements.FanoutMaintainARM64Closing

namespace Libp2p.FanoutMaintain.ARM64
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
  tested : State
  first : State
  filtered : State

def staleEvents (c : Call) :=
  expireEvents c ++ if (c.a.q.flags ||| c.a.q.peers) ||| c.a.q.mesh = 0 then releaseEvents c else []

def rebuildEvents (c : Call) :=
  resetEvents c ++ (List.range c.a.q.count).flatMap (clearEvents c) ++
    (clearedEvents c ++ rewindEvents c) ++
    (List.range (retained c.a.q).length).flatMap (keepEvents c) ++ keptEvents c ++ capacityEvents c

def Filter (c : Call) (d : Checkpoints) :=
  if expired c.a.q then
    Segment c.base d.tested (staleEvents c) d.filtered
  else
    Segment c.base d.tested (intakeEvents c) d.first ∧
    ScanRun c (c.base+100) (intake c.a.q) d.first d.filtered

def Placed (c : Call) (t : State) :=
  t.readReg64 .x0 = c.a.peers ∧
  t.readReg64 .x1 = c.a.column ∧
  t.readReg64 .x2 = c.a.transfer ∧
  t.readReg64 .x3 = c.a.list

def Fill (c : Call) (d : Checkpoints) :=
  if (retained c.a.q).length < goal c.a.q then
    Segment c.base d.entered (chooseEvents c) d.collect ∧
    ScanRun c (c.base+240) (initial c.a.q) d.collect d.collected ∧
    Segment c.base d.collected (setupEvents c) d.draw ∧
    DrawRun c d.draw d.drawn ∧
    Segment c.base d.drawn (drawEvents c) d.start ∧
    Segment c.base d.start (walkEvents c (limit c.a.q)) d.done ∧
    Segment c.base d.done (stopEvents c) d.ready
  else d.ready = d.entered

def Execution (c : Call) (s : State) (d : Checkpoints) (u : State) :=
  Segment c.base s (leadEvents c) d.tested ∧ Filter c d ∧
  Segment c.base d.filtered (rebuildEvents c) d.entered ∧ Fill c d ∧
  Segment c.base d.ready (restoreEvents c) u

def Nested (c : Call) (d : Checkpoints) :=
  (¬expired c.a.q → Placed c d.first) ∧ ((retained c.a.q).length < goal c.a.q → Placed c d.collect)

def Value (c : Call) (u : State) := u.readReg64 .x0 = 0 ∧
  Output c.a u.mem.read64 u.mem.read32

def Good (c : Call) (s : State) (d : Checkpoints) (u : State) :=
  Value c u ∧ ABI s u ∧ Same c s u.mem ∧ Nested c d

end Libp2p.FanoutMaintain.ARM64
