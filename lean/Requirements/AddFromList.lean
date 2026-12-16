import Reference.AddFromList
import Requirements.MeshAdd

namespace Libp2p.AddFromList

structure Valid (q : Request) : Prop where
  count : q.rows.length ≤ 65535
  unique : (q.rows.map MeshAdd.Request.peer).Nodup
  slots : ∀ x ∈ q.rows, x.peer < 2^32 ∧ x.topic = q.topic ∧ x.now = q.now ∧
    x.graft.heap.extent = q.size ∧ MeshAdd.Valid x

def Header (read : Word → Word) (arg : Word) (q : Request) :=
  read arg = word q.topic ∧ read (arg+8) = word q.rows.length ∧ read (arg+16) = q.now

def Peers (read : Word → Word) : Word → List Entry → Prop
  | _, [] => True
  | cursor, x::xs => read cursor = word x.peer ∧ Peers read (cursor+4) xs

def Outcome (q : Request) := ∀ x ∈ q.rows, MeshAdd.Outcome x ∧ x.topic = q.topic ∧ x.now = q.now

end Libp2p.AddFromList
