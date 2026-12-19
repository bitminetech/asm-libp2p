import Models.GossipPeerDownRISCV64Trace
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)


structure ChildTrace where
  pre : MeshRemove.RISCV64.Events
  body : MeshRemove.RISCV64.ChildEvents
  post : MeshRemove.RISCV64.Events

def ChildTrace.bounded (x : ChildTrace) (k : MeshRemove.RISCV64.Call) :=
  (MeshRemove.RISCV64.lead k).length + x.pre.length + x.body.length + x.post.length +
    (MeshRemove.RISCV64.tailTrace k).length ≤ 1006

def ChildTrace.safe (x : ChildTrace) (k : MeshRemove.RISCV64.Call) :=
  ScoreMeshLeave.RISCV64.Safe k.child x.pre ∧ ScoreMeshLeave.RISCV64.Traffic k.child x.body ∧
  ScoreMeshLeave.RISCV64.Safe k.child x.post

abbrev Plan := Word → Word → Row → ChildTrace

def Leave (p : Mapping) (c : Call) (plan : Plan) (cell topic : Word) (row : Row) (t u : Machine) :=
  if joined row then
    let tr := plan cell topic row
    ∃ a b, Segment c.base c.caller t (testJoined c cell ++ prepareLeave c) a ∧
      MeshRemove.RISCV64.Run (c.child cell topic row) p a tr.pre tr.body tr.post b ∧
      Segment c.base c.caller b (reload c) u
  else Segment c.base c.caller t (testJoined c cell) u

def Body (p : Mapping) (c : Call) (plan : Plan) (cell topic : Word) (row : Row) (t u : Machine) :=
  if active row then
    ∃ a, Leave p c plan cell topic row t a ∧
      Segment c.base c.caller a (countEvents c cell topic ++ if released row then release c topic else []) u
  else t = u

def Iteration (p : Mapping) (c : Call) (plan : Plan) (cell topic : Word) (row : Row) (t u : Machine) :=
  ∃ a b, Segment c.base c.caller t (testCount c ++ testUsed c topic) a ∧
    Body p c plan cell topic row a b ∧ Segment c.base c.caller b (advance c) u

def Scan (p : Mapping) (c : Call) (plan : Plan) : Word → Word → List Row → Machine → Machine → Prop
  | _, _, [], t, u => Segment c.base c.caller t (testCount c ++ restore c) u
  | cell, topic, row :: rest, t, u =>
    ∃ a, Iteration p c plan cell topic row t a ∧ Scan p c plan (cell+64) (topic+456) rest a u

def Nested (c : Call) (plan : Plan) (cell topic : Word) (row : Row) :=
  active row → joined row → (plan cell topic row).bounded (c.child cell topic row) ∧
    (plan cell topic row).safe (c.child cell topic row)

def NestedAll (c : Call) (plan : Plan) : Word → Word → List Row → Prop
  | _, _, [] => True
  | cell, topic, row :: rs =>
    Nested c plan cell topic row ∧ NestedAll c plan (cell+64) (topic+456) rs

end Libp2p.GossipPeerDown.RISCV64
