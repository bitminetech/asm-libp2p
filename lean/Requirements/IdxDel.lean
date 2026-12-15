import Reference.IdxDel

namespace Libp2p.IdxDel

structure Valid (q : Request) : Prop where
  lower : 2 ≤ q.slots
  upper : q.slots ≤ 33554432
  stride : 40 ≤ q.stride
  aligned : q.stride % 8 = 0
  fit : q.slots / 2 * q.stride < 2^64
  vacancy : q.entries.length < q.slots
  bounds : ∀ e ∈ q.target :: q.entries, e.index < q.slots / 2 ∧ e.data.size = 32

def recordSize (q : Request) := q.slots / 2 * q.stride

def Layout (q : Request) (p a t : Word) : Prop :=
  p.toNat % 8 = 0 ∧ a.toNat % 8 = 0 ∧ t.toNat % 8 = 0 ∧
  p.toNat + 4*q.slots ≤ 2^64 ∧ a.toNat + 24 ≤ 2^64 ∧ t.toNat + recordSize q ≤ 2^64

end Libp2p.IdxDel
