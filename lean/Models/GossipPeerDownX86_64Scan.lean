import Models.GossipPeerDownX86_64Trace
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

abbrev ChildTrace := List Observation

abbrev Plan := Word → Word → Row → ChildTrace

def Leave (rights : Rights) (c : Call) (plan : Plan) (cell topic : Word) (row : Row) (t u : Cpu) :=
  if joined row then
    let tr := plan cell topic row
    ∃ a b, Segment rights c.base t (testJoined c cell ++ prepareLeave c) a ∧
      MeshRemove.X86_64.Execution rights (c.base+8896) a b row.leave ∧
      MeshRemove.X86_64.events (c.base+8896) a row.leave = tr ∧
      Segment rights c.base b (reload c) u
  else Segment rights c.base t (testJoined c cell) u

def Body (rights : Rights) (c : Call) (plan : Plan) (cell topic : Word) (row : Row) (t u : Cpu) :=
  if active row then
    ∃ a, Leave rights c plan cell topic row t a ∧
      Segment rights c.base a (countEvents c cell topic ++ if released row then release c topic else []) u
  else t = u

def Iteration (rights : Rights) (c : Call) (plan : Plan) (cell topic : Word) (row : Row) (t u : Cpu) :=
  ∃ a b, Segment rights c.base t (testCount c ++ testUsed c topic) a ∧
    Body rights c plan cell topic row a b ∧ Segment rights c.base b (advance c) u

def Scan (rights : Rights) (c : Call) (plan : Plan) : Word → Word → List Row → Cpu → Cpu → Prop
  | _, _, [], t, u => Segment rights c.base t (testCount c ++ restore c) u
  | cell, topic, row :: rest, t, u =>
    ∃ a, Iteration rights c plan cell topic row t a ∧ Scan rights c plan (cell+64) (topic+456) rest a u

def Nested (_c : Call) (plan : Plan) (cell topic : Word) (row : Row) :=
  active row → joined row → (plan cell topic row).length ≤ 41

def NestedAll (c : Call) (plan : Plan) : Word → Word → List Row → Prop
  | _, _, [] => True
  | cell, topic, row :: rs =>
    Nested c plan cell topic row ∧ NestedAll c plan (cell+64) (topic+456) rs

end Libp2p.GossipPeerDown.X86_64
