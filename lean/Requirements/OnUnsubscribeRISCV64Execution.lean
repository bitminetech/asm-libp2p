import Requirements.OnUnsubscribeRISCV64Closing
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

abbrev RowTrace := Option (PruneTrace × LeaveTrace)
abbrev Report := Option (List RowTrace × AnnounceTrace × Bool)

def Departure (c : Call) (p : Mapping) (i j : Nat) (s t : Machine) (tr : RowTrace) :=
  if joined (c.a.q.row j) then
    ∃ x y v w xs ys, Segment c.base c.caller s (pruneEvents c) x ∧
      PruneRun c p j x y xs ∧ Segment c.base c.caller y (leaveEvents c) v ∧
      LeaveRun c p i j v w ys ∧ Segment c.base c.caller w (recoverEvents c) t ∧ tr = some (xs,ys)
  else t = s ∧ tr = none

def PeersRun (c : Call) (p : Mapping) (i : Nat) :
    Nat → Nat → Machine → Machine → List RowTrace → Prop
  | 0, _, s, t, tr => Segment c.base c.caller s (moreEvents c) t ∧ tr = []
  | n+1, j, s, t, tr =>
    ∃ x y z h tail, Segment c.base c.caller s (moreEvents c ++ memberEvents c i j) x ∧
      Departure c p i j x y h ∧ Segment c.base c.caller y (nextEvents c) z ∧
      PeersRun c p i n (j+1) z t tail ∧ tr = h::tail

def finalEvents (c : Call) (i : Nat) (free : Bool) :=
  if free then tidyEvents c i ++ clearEvents c i else tidyEvents c i

def ActiveRun (c : Call) (p : Mapping) (i : Nat) (s t : Machine) (tr : Report) :=
  ∃ a b d v xs ys,
    Segment c.base c.caller s (prepareEvents c i) a ∧ PeersRun c p i c.a.q.peers 0 a b xs ∧
    Segment c.base c.caller b (sendEvents c) d ∧ AnnounceRun c p i d v ys ∧
    Segment c.base c.caller v (finalEvents c i (decide (release c.a i (view p v)))) t ∧
    tr = some (xs,ys,decide (release c.a i (view p v)))

def Ending (c : Call) (p : Mapping) (s t : Machine) (tr : Report) : Prop :=
  match OnUnsubscribe.target c.a.q with
  | none => t = s ∧ tr = none
  | some i => ∃ a, Segment c.base c.caller s (selectEvents c i) a ∧
      if subscribed (c.a.q.topic i) then ActiveRun c p i a t tr else t = a ∧ tr = none

def Execution (c : Call) (p : Mapping) (s : Machine) (tr : Report) (u : Machine) :=
  ∃ a b d, Segment c.base c.caller s (leadEvents c) a ∧
    Segment c.base c.caller a (lookupEvents c) b ∧ Ending c p b d tr ∧
    Segment c.base c.caller d (restoreEvents c) u

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ Environment c p s

def Value (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some 0#64 ∧
  (result c p s).2 (project c.a (view p u))

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p s u ∧ ABI c p s u ∧ Same c p s u

/-- Public topic retention fields in the reference state immediately
    after broadcasting. Queue bodies and private stack bytes are absent. -/
def retention (c : Call) (i : Nat) (m : Arm64.Memory) :=
  (m.read64 (c.a.topic i+8),m.read64 (c.a.topic i+312),
    m.read64 (c.a.topic i+288),m.read64 (c.a.topic i+296))

def SamePublic (c : Call) (p q : Mapping) (s t : Machine) :=
  ∀ i, active c.a.q i → ∀ m n,
    published c p s i (project c.a m) →
    published c q t i (project c.a n) → retention c i m = retention c i n

def TidyInput (c : Call) (p : Mapping) (s : Machine) (tr : Report) :=
  ∀ xs ys b, tr = some (xs,ys,b) → ∃ i m, active c.a.q i ∧
    published c p s i (project c.a m) ∧ b = decide (release c.a i m)

end Libp2p.OnUnsubscribe.RISCV64
