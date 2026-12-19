import Models.MuxErrorRISCV64Nested
import Models.MuxErrorRISCV64Events
import Requirements.MuxErrorRISCV64Closing
import Models.MuxErrorHistory
import Models.MuxErrorRISCV64Sites
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


abbrev Environment (c : Call) (p : Mapping) (s : Machine) := CloseEnvironment c p s

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (fun q before => (0, closeState c p q before)) c.a.q (initial c.a (view p s))

abbrev Report := ConnClose.RISCV64.Report

def beginEvents (c : Call) := leadEvents c ++ prepareEvents c ++ closeCallEvents c

def Execution (c : Call) (p : Mapping) (s : Machine) (tr : Report) (u : Machine) :=
  ∃ a b, Segment c.base c.caller s (beginEvents c) a ∧ CloseRun c p a tr b ∧ Segment c.base c.caller b (restoreEvents c) u

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ Environment c p s

def Value (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some 0#64 ∧
  (result c p s).2 (project c.a (view p u))

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p s u ∧ ABI c p s u ∧ Same c p s u


end Libp2p.MuxError.RISCV64
