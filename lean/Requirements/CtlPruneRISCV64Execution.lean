import Requirements.CtlPruneRISCV64Closing
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def backoffEvents (c : Call) (i : Nat) :=
  if (c.a.q.row i).backoff < deadline c.a.q then timeoutEvents c i ++ extendEvents c i
  else timeoutEvents c i

def Departure (c : Call) (p : Mapping) (i : Nat) (s t : Machine) (ys : Option LeaveTrace) :=
  if joined (c.a.q.row i) then
    ∃ a xs, Segment c.base c.caller s (removeEvents c) a ∧ LeaveRun c p i a t xs ∧ ys = some xs
  else t = s ∧ ys = none

def Ending (c : Call) (p : Mapping) (s t : Machine) (ys : Option LeaveTrace) : Prop :=
  match CtlPrune.target c.a.q with
  | none => t = s ∧ ys = none
  | some i => ∃ a b, Segment c.base c.caller s (selectEvents c i) a ∧
      Departure c p i a b ys ∧ Segment c.base c.caller b (backoffEvents c i) t

def Execution (c : Call) (p : Mapping) (s : Machine) (es : List Observation)
    (ys : Option LeaveTrace) (u : Machine) :=
  ∃ a b d v, Segment c.base c.caller s (leadEvents c) a ∧
    Decoding c p (c.a.q.input.length+1) 0 a b es ∧
    Segment c.base c.caller b (lookupEvents c) d ∧ Ending c p d v ys ∧
    Segment c.base c.caller v (restoreEvents c) u

def endingCost (c : Call) (ys : Option LeaveTrace) :=
  match CtlPrune.target c.a.q with
  | none => 0
  | some i => (selectEvents c i).length + (backoffEvents c i).length +
      match ys with
      | none => 0
      | some xs => (removeEvents c).length + leaveCost c i xs

def Bounded (c : Call) (es : List Observation) (ys : Option LeaveTrace) :=
  (leadEvents c).length + es.length + (lookupEvents c).length + endingCost c ys +
    (restoreEvents c).length ≤ 1100 + 612*(c.a.q.input.length+1) + 2400*c.a.q.count

def Value (c : Call) (p : Mapping) (u : Machine) :=
  u.regs.get? .x10 = some 0 ∧
  Output .riscv64 c.a (view p u).read64

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p u ∧ ABI c p s u ∧ Same c p s u

end Libp2p.CtlPrune.RISCV64
