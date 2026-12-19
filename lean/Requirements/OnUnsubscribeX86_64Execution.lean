import Requirements.OnUnsubscribeX86_64Closing

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

abbrev RowTrace := Option (PruneTrace × LeaveTrace)
abbrev Report := Option (List RowTrace × AnnounceTrace × Bool)

def Departure (rights : Rights) (c : Call) (i j : Nat) (s t : Cpu) (tr : RowTrace) :=
  if joined (c.a.q.row j) then
    ∃ x y v w xs ys, Segment rights c.base s (pruneEvents c) x ∧
      PruneRun rights c j x y xs ∧ Segment rights c.base y (leaveEvents c) v ∧
      LeaveRun rights c i j v w ys ∧ Segment rights c.base w (recoverEvents c) t ∧ tr = some (xs,ys)
  else t = s ∧ tr = none

def PeersRun (rights : Rights) (c : Call) (i : Nat) :
    Nat → Nat → Cpu → Cpu → List RowTrace → Prop
  | 0, _, s, t, tr => Segment rights c.base s (moreEvents c) t ∧ tr = []
  | n+1, j, s, t, tr =>
    ∃ x y z h tail, Segment rights c.base s (moreEvents c ++ memberEvents c i j) x ∧
      Departure rights c i j x y h ∧ Segment rights c.base y (nextEvents c) z ∧
      PeersRun rights c i n (j+1) z t tail ∧ tr = h::tail

def finalEvents (c : Call) (i : Nat) (free : Bool) :=
  if free then tidyEvents c i ++ clearEvents c i else tidyEvents c i

def ActiveRun (rights : Rights) (c : Call) (i : Nat) (s t : Cpu) (tr : Report) :=
  ∃ a b d v xs ys,
    Segment rights c.base s (prepareEvents c i) a ∧ PeersRun rights c i c.a.q.peers 0 a b xs ∧
    Segment rights c.base b (sendEvents c) d ∧ AnnounceRun rights c i d v ys ∧
    Segment rights c.base v (finalEvents c i (decide (release c.a i (byteView v.mem)))) t ∧
    tr = some (xs,ys,decide (release c.a i (byteView v.mem)))

def Ending (rights : Rights) (c : Call) (s t : Cpu) (tr : Report) : Prop :=
  match OnUnsubscribe.target c.a.q with
  | none => t = s ∧ tr = none
  | some i => ∃ a, Segment rights c.base s (selectEvents c i) a ∧
      if subscribed (c.a.q.topic i) then ActiveRun rights c i a t tr else t = a ∧ tr = none

def Execution (rights : Rights) (c : Call) (s : Cpu) (tr : Report) (u : Cpu) :=
  ∃ a b d, Segment rights c.base s (leadEvents c) a ∧
    Segment rights c.base a (lookupEvents c) b ∧ Ending rights c b d tr ∧
    Segment rights c.base d (restoreEvents c) u

def Entry (rights : Rights) (c : Call) (s : Cpu) := Boundary rights c s ∧ Environment rights c s

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = 0 ∧
  (result c s).2 (project c.a (byteView u.mem))

def Good (c : Call) (s u : Cpu) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem

/-- Public topic retention fields in the reference state immediately
    after broadcasting. Queue bodies and private stack bytes are absent. -/
def retention (c : Call) (i : Nat) (m : Arm64.Memory) :=
  (m.read64 (c.a.topic i+8),m.read64 (c.a.topic i+312),
    m.read64 (c.a.topic i+288),m.read64 (c.a.topic i+296))

def SamePublic (c : Call) (s t : Cpu) :=
  ∀ i, active c.a.q i → ∀ m n,
    published c s i (project c.a m) →
    published c t i (project c.a n) → retention c i m = retention c i n

def TidyInput (c : Call) (s : Cpu) (tr : Report) :=
  ∀ xs ys b, tr = some (xs,ys,b) → ∃ i m, active c.a.q i ∧
    published c s i (project c.a m) ∧ b = decide (release c.a i m)

end Libp2p.OnUnsubscribe.X86_64
