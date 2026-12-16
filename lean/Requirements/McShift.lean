import Reference.McShift
import Requirements.McDropTail

namespace Libp2p.McShift

structure RowValid (c : Config) (r : Row) (rs : List Row) : Prop where
  index : r.del.target.index = McTail.tailIndex c.capacity c.head (rs.length+1)
  stride : r.del.stride = c.stride
  upper : c.capacity ≤ McArgs.maxCapacity
  head : c.head < c.capacity
  used : rs.length+1 ≤ c.capacity
  eviction : expired c r = true → McDropTail.Valid (dropRequest c r rs) ∧
    IdxDel.Valid r.del ∧ r.heap.extent = c.extent

def ValidRows (c : Config) : List Row → Prop
  | [] => True
  | r :: rs => RowValid c r rs ∧ (expired c r = true → ValidRows c rs)

structure Valid (q : Request) : Prop where
  ring : McTail.Layout q.cfg.extent q.cfg.entries q.cfg.capacity q.cfg.index
    q.cfg.stride q.cfg.head q.rows.length
  rows : ValidRows q.cfg q.rows

structure Fields (read : Word → Word) (p : Word) (c : Config) : Prop where
  head : read (p+1544) = word c.head
  capacity : read (p+1400) = word c.capacity
  stride : read (p+1416) = word c.stride
  entries : read (p+1392) = word c.entries
  now : read (p+1568) = c.now
  ttl : read (p+808) = c.ttl

end Libp2p.McShift
