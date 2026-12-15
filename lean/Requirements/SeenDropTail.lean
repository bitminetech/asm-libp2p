import Reference.SeenDropTail
import Requirements.IdxDel

namespace Libp2p.SeenDropTail

structure Valid (q : Request) : Prop where
  lower : q.head < q.capacity
  upper : q.capacity ≤ SeenArgs.maxCapacity
  used : q.used ≤ q.capacity
  slots : q.del.slots = 2 * q.capacity
  stride : q.del.stride = SeenTail.entryBytes
  target : q.used ≠ 0 → q.del.target.index = oldest q
  present : q.used ≠ 0 → ∃ x ∈ q.del.entries, x.index = q.del.target.index


/-- Every byte of the three deletion buffers is outside the count word. -/
structure Separate (q : IdxDel.Request) (index arg table : Word) (outside : Word → Prop) : Prop where
  header : ∀ j < 24, outside (arg + word j)
  indexBytes : ∀ j < 4*q.slots, outside (index + word j)
  rows : ∀ j < IdxDel.recordSize q, outside (table + word j)

end Libp2p.SeenDropTail
