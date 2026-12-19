import Models.GossipPeerDownARM64Trace
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ChildTrace := List Observation

abbrev Plan := Word → Word → Row → ChildTrace

def Leave (c : Call) (plan : Plan) (cell topic : Word) (row : Row) (t u : State) :=
  if joined row then
    let tr := plan cell topic row
    ∃ a b, Segment c.base t (testJoined c cell ++ prepareLeave c) a ∧
      MeshRemove.ARM64.Execution (c.base+7904) a b row.leave ∧
      MeshRemove.ARM64.events (c.base+7904) a row.leave = tr ∧
      Segment c.base b (reload c) u
  else Segment c.base t (testJoined c cell) u

def Body (c : Call) (plan : Plan) (cell topic : Word) (row : Row) (t u : State) :=
  if active row then
    ∃ a, Leave c plan cell topic row t a ∧
      Segment c.base a (countEvents c cell topic ++ if released row then release c topic else []) u
  else t = u

def Iteration (c : Call) (plan : Plan) (cell topic : Word) (row : Row) (t u : State) :=
  ∃ a b, Segment c.base t (testCount c ++ testUsed c topic) a ∧
    Body c plan cell topic row a b ∧ Segment c.base b (advance c) u

def Scan (c : Call) (plan : Plan) : Word → Word → List Row → State → State → Prop
  | _, _, [], t, u => Segment c.base t (testCount c ++ restore c) u
  | cell, topic, row :: rest, t, u =>
    ∃ a, Iteration c plan cell topic row t a ∧ Scan c plan (cell+64) (topic+456) rest a u

def Nested (_c : Call) (plan : Plan) (cell topic : Word) (row : Row) :=
  active row → joined row → (plan cell topic row).length ≤ 38

def NestedAll (c : Call) (plan : Plan) : Word → Word → List Row → Prop
  | _, _, [] => True
  | cell, topic, row :: rs =>
    Nested c plan cell topic row ∧ NestedAll c plan (cell+64) (topic+456) rs

end Libp2p.GossipPeerDown.ARM64
