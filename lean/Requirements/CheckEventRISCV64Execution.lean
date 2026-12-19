import Requirements.CheckEventRISCV64ABI

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


def childEvents (c : Call) := CheckAddr.RISCV64.trace c.child

structure CallRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : CheckAddr.RISCV64.Entry c.child p t
  run : CheckAddr.RISCV64.Run c.child t u

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ p.executable c.resume

def Ending (c : Call) (p : Mapping) (t u : Machine) : Verdict → Prop
  | .reject => Segment c.base c.caller t (invalidEvents c) u
  | .accept => Segment c.base c.caller t (acceptEvents c) u
  | .checkAddress => ∃ y, Segment c.base c.caller t (delegateEvents c) y ∧ CallRun c p y u

def Execution (c : Call) (p : Mapping) (s : Machine) (xs : List Gate) (u : Machine) :=
  Walk c.a.q .g0 xs (finish (validate c.a.q)) ∧
  ∃ x t z, Segment c.base c.caller s (setupEvents c) x ∧
    Segment c.base c.caller x (xs.flatMap (events c)) t ∧ Ending c p t z (validate c.a.q) ∧
    Segment c.base c.caller z (cleanupEvents c) u

def closingCost (c : Call) : Verdict → Nat
  | .reject => (invalidEvents c).length
  | .accept => (acceptEvents c).length
  | .checkAddress => (delegateEvents c).length + (childEvents c).length

def Bounded (c : Call) (xs : List Gate) :=
  (setupEvents c).length + (xs.flatMap (events c)).length +
    closingCost c (validate c.a.q) + (cleanupEvents c).length ≤ 9049

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some ((status c.a.q)) ∧ ABI c p s u ∧ Same c p s u

end Libp2p.CheckEvent.RISCV64
