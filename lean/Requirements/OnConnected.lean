import Reference.OnConnected

namespace Libp2p.OnConnected

def extent (q : Request) := q.geom.start + q.geom.count * 1680
structure Valid (q : Request) : Prop where
  geometry : Conn.Valid (extent q) q.geom
  capacity : q.used ≤ 768
  transport : hit q → q.flags &&& 64 = 0

def Outcome (q : Request) :=
  (wire q).length = 28 ∧
  (status q = 0 ↔ ¬hit q ∨ q.used + 28 ≤ NoiseOut.capacity) ∧
  (status q = 1 ↔ hit q ∧ NoiseOut.capacity < q.used + 28) ∧
  (dialing q → security q = Slot.high32 q.handle ||| 12884901888)

end Libp2p.OnConnected
