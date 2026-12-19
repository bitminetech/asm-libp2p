import Requirements.FanoutMaintainRISCV64Closing
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Checkpoints where
  entered : Machine
  collect : Machine
  collected : Machine
  draw : Machine
  drawn : Machine
  start : Machine
  done : Machine
  ready : Machine
  tested : Machine
  first : Machine
  filtered : Machine

def staleEvents (c : Call) :=
  expireEvents c ++ if (c.a.q.flags ||| c.a.q.peers) ||| c.a.q.mesh = 0 then releaseEvents c else []

def rebuildEvents (c : Call) :=
  resetEvents c ++ (List.range c.a.q.count).flatMap (clearEvents c) ++
    (clearedEvents c ++ rewindEvents c) ++
    (List.range (retained c.a.q).length).flatMap (keepEvents c) ++ keptEvents c ++ capacityEvents c

def Filter (p : Mapping) (c : Call) (d : Checkpoints) :=
  if expired c.a.q then
    Segment c.base c.caller d.tested (staleEvents c) d.filtered
  else
    Segment c.base c.caller d.tested (intakeEvents c) d.first ∧
    ScanRun c p (c.base+112) (intake c.a.q) d.first d.filtered

def Placed (c : Call) (t : Machine) :=
  t.regs.get? .x10 = some c.a.peers ∧
  t.regs.get? .x11 = some c.a.column ∧
  t.regs.get? .x12 = some c.a.transfer ∧
  t.regs.get? .x13 = some c.a.list

def Fill (p : Mapping) (c : Call) (d : Checkpoints) :=
  if (retained c.a.q).length < goal c.a.q then
    Segment c.base c.caller d.entered (chooseEvents c) d.collect ∧
    ScanRun c p (c.base+268) (initial c.a.q) d.collect d.collected ∧
    Segment c.base c.caller d.collected (setupEvents c) d.draw ∧
    DrawRun c d.draw d.drawn ∧
    Segment c.base c.caller d.drawn (drawEvents c) d.start ∧
    Segment c.base c.caller d.start (walkEvents c (limit c.a.q)) d.done ∧
    Segment c.base c.caller d.done (stopEvents c) d.ready
  else d.ready = d.entered

def Execution (p : Mapping) (c : Call) (s : Machine) (d : Checkpoints) (u : Machine) :=
  Segment c.base c.caller s (leadEvents c) d.tested ∧ Filter p c d ∧
  Segment c.base c.caller d.filtered (rebuildEvents c) d.entered ∧ Fill p c d ∧
  Segment c.base c.caller d.ready (restoreEvents c) u

def Nested (c : Call) (d : Checkpoints) :=
  (¬expired c.a.q → Placed c d.first) ∧ ((retained c.a.q).length < goal c.a.q → Placed c d.collect)

def Value (p : Mapping) (c : Call) (u : Machine) := u.regs.get? .x10 = some 0#64 ∧
  Output c.a (view p u).read64 (view p u).read32

def Good (p : Mapping) (c : Call) (s : Machine) (d : Checkpoints) (u : Machine) :=
  Value p c u ∧ ABI c p s u ∧ Same c p s u ∧ Nested c d

end Libp2p.FanoutMaintain.RISCV64
