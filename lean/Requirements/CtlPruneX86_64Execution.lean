import Requirements.CtlPruneX86_64Closing

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def backoffEvents (c : Call) (i : Nat) :=
  if (c.a.q.row i).backoff < deadline c.a.q then timeoutEvents c i ++ extendEvents c i
  else timeoutEvents c i

def Departure (rights : Rights) (c : Call) (i : Nat) (s t : Cpu) (ys : Option LeaveTrace) :=
  if joined (c.a.q.row i) then
    ∃ a xs, Segment rights c.base s (removeEvents c) a ∧ LeaveRun rights c i a t xs ∧ ys = some xs
  else t = s ∧ ys = none

def Ending (rights : Rights) (c : Call) (s t : Cpu) (ys : Option LeaveTrace) : Prop :=
  match CtlPrune.target c.a.q with
  | none => t = s ∧ ys = none
  | some i => ∃ a b, Segment rights c.base s (selectEvents c i) a ∧
      Departure rights c i a b ys ∧ Segment rights c.base b (backoffEvents c i) t

def Execution (rights : Rights) (c : Call) (s : Cpu) (es : List Observation)
    (ys : Option LeaveTrace) (u : Cpu) :=
  ∃ a b d v, Segment rights c.base s (leadEvents c) a ∧
    Decoding rights c (c.a.q.input.length+1) 0 a b es ∧
    Segment rights c.base b (lookupEvents c) d ∧ Ending rights c d v ys ∧
    Segment rights c.base v (restoreEvents c) u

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

def Value (c : Call) (u : Cpu) :=
  u.regs.rax = 0 ∧
  Output .x86_64 c.a (read u.mem)

def Good (c : Call) (s u : Cpu) :=
  Value c u ∧ ABI s u ∧ Same c s u.mem

end Libp2p.CtlPrune.X86_64
