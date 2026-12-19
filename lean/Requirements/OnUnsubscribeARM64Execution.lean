import Requirements.OnUnsubscribeARM64Closing

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

abbrev RowTrace := Option (PruneTrace × LeaveTrace)
abbrev Report := Option (List RowTrace × AnnounceTrace × Bool)

def Departure (c : Call) (i j : Nat) (s t : State) (tr : RowTrace) :=
  if joined (c.a.q.row j) then
    ∃ x y v w xs ys, Segment c.base s (pruneEvents c) x ∧
      PruneRun c j x y xs ∧ Segment c.base y (leaveEvents c) v ∧
      LeaveRun c i j v w ys ∧ Segment c.base w (recoverEvents c) t ∧ tr = some (xs,ys)
  else t = s ∧ tr = none

def PeersRun (c : Call) (i : Nat) :
    Nat → Nat → State → State → List RowTrace → Prop
  | 0, _, s, t, tr => Segment c.base s (moreEvents c) t ∧ tr = []
  | n+1, j, s, t, tr =>
    ∃ x y z h tail, Segment c.base s (moreEvents c ++ memberEvents c i j) x ∧
      Departure c i j x y h ∧ Segment c.base y (nextEvents c) z ∧
      PeersRun c i n (j+1) z t tail ∧ tr = h::tail

def finalEvents (c : Call) (i : Nat) (free : Bool) :=
  if free then tidyEvents c i ++ clearEvents c i else tidyEvents c i

def ActiveRun (c : Call) (i : Nat) (s t : State) (tr : Report) :=
  ∃ a b d v xs ys,
    Segment c.base s (prepareEvents c i) a ∧ PeersRun c i c.a.q.peers 0 a b xs ∧
    Segment c.base b (sendEvents c) d ∧ AnnounceRun c i d v ys ∧
    Segment c.base v (finalEvents c i (decide (release c.a i v.mem))) t ∧
    tr = some (xs,ys,decide (release c.a i v.mem))

def Ending (c : Call) (s t : State) (tr : Report) : Prop :=
  match OnUnsubscribe.target c.a.q with
  | none => t = s ∧ tr = none
  | some i => ∃ a, Segment c.base s (selectEvents c i) a ∧
      if subscribed (c.a.q.topic i) then ActiveRun c i a t tr else t = a ∧ tr = none

def Execution (c : Call) (s : State) (tr : Report) (u : State) :=
  ∃ a b d, Segment c.base s (leadEvents c) a ∧
    Segment c.base a (lookupEvents c) b ∧ Ending c b d tr ∧
    Segment c.base d (restoreEvents c) u

def Entry (c : Call) (s : State) := Boundary c s ∧ Environment c s

def Value (c : Call) (s u : State) :=
  u.readReg64 .x0 = 0 ∧
  (result c s).2 (project c.a u.mem)

def Good (c : Call) (s u : State) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem

/-- Public topic retention fields in the reference state immediately
    after broadcasting. Queue bodies and private stack bytes are absent. -/
def retention (c : Call) (i : Nat) (m : Arm64.Memory) :=
  (m.read64 (c.a.topic i+8),m.read64 (c.a.topic i+312),
    m.read64 (c.a.topic i+288),m.read64 (c.a.topic i+296))

def SamePublic (c : Call) (s t : State) :=
  ∀ i, active c.a.q i → ∀ m n,
    published c s i (project c.a m) →
    published c t i (project c.a n) → retention c i m = retention c i n

def TidyInput (c : Call) (s : State) (tr : Report) :=
  ∀ xs ys b, tr = some (xs,ys,b) → ∃ i m, active c.a.q i ∧
    published c s i (project c.a m) ∧ b = decide (release c.a i m)

end Libp2p.OnUnsubscribe.ARM64
