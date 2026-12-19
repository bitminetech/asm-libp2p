import Models.ConnTeardownRISCV64Route
import Requirements.ConnTeardownRISCV64Closing
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


structure Report where
  streams : List Checkpoint
  route : RouteLog
  release : Checkpoint

def Execution (c : Call) (p : Mapping) (s : Machine) (tr : Report) (u : Machine) :=
  ∃ a b d f, Segment c.base c.caller s (leadEvents c) a ∧
    StreamsRun c p c.a.q.streams a b tr.streams ∧
    RouteRun c p b d tr.route ∧ ClearRun c p d f tr.release ∧
    Segment c.base c.caller f (restoreEvents c) u

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ Environment c p s

def Value (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some 0#64 ∧
  (result c p s).2 (project c.a (view p u))

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p s u ∧ ABI c p s u ∧ Same c p s u


end Libp2p.ConnTeardown.RISCV64
