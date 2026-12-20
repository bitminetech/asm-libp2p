import Requirements.RpcSub

namespace Libp2p.RpcSub

def offMesh (q : Request) (i : Nat) := member q i &&& 2 = 0
instance (q : Request) (i : Nat) : Decidable (offMesh q i) := by unfold offMesh; infer_instance
def afterFlags (q : Request) (i : Nat) :=
  if offMesh q i then member q i else MeshRemove.remaining (q.membership i)
def afterMesh (q : Request) (i : Nat) :=
  if offMesh q i then (q.membership i).mesh else (q.membership i).mesh-1
def afterFanout (q : Request) (i : Nat) := q.fanout i - ((afterFlags q i >>> 2) &&& 1)
def unused (q : Request) (i : Nat) := TopicTidy.releases (q.membership i).departure.flags
  (q.subscribers i-1) (afterMesh q i) (afterFanout q i)
instance (q : Request) (i : Nat) : Decidable (unused q i) := by unfold unused; infer_instance

end Libp2p.RpcSub
