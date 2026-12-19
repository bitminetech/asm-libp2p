import Requirements.CtlPruneARM64Closing

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def backoffEvents (c : Call) (i : Nat) :=
  if (c.a.q.row i).backoff < deadline c.a.q then timeoutEvents c i ++ extendEvents c i
  else timeoutEvents c i

def Departure (c : Call) (i : Nat) (s t : State) (ys : Option LeaveTrace) :=
  if joined (c.a.q.row i) then
    ∃ a xs, Segment c.base s (removeEvents c) a ∧ LeaveRun c i a t xs ∧ ys = some xs
  else t = s ∧ ys = none

def Ending (c : Call) (s t : State) (ys : Option LeaveTrace) : Prop :=
  match CtlPrune.target c.a.q with
  | none => t = s ∧ ys = none
  | some i => ∃ a b, Segment c.base s (selectEvents c i) a ∧
      Departure c i a b ys ∧ Segment c.base b (backoffEvents c i) t

def Execution (c : Call) (s : State) (es : List Observation)
    (ys : Option LeaveTrace) (u : State) :=
  ∃ a b d v, Segment c.base s (leadEvents c) a ∧
    Decoding c (c.a.q.input.length+1) 0 a b es ∧
    Segment c.base b (lookupEvents c) d ∧ Ending c d v ys ∧
    Segment c.base v (restoreEvents c) u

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

def Value (c : Call) (u : State) :=
  u.readReg64 .x0 = 0 ∧
  Output .arm64 c.a u.mem.read64

def Good (c : Call) (s u : State) :=
  Value c u ∧ ABI s u ∧ Same c s u.mem

end Libp2p.CtlPrune.ARM64
