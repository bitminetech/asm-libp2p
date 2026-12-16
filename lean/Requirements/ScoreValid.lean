import Reference.ScoreValid
import Requirements.ScoreDelivery

namespace Libp2p.ScoreValid

structure Valid (q : Request) : Prop where
  sender : 0 < q.rows.length
  credits : q.rows.map Delivery.firstCredit = 1 :: List.replicate (q.rows.length-1) 0
  count : q.rows.length ≤ 13
  slots : ∀ x ∈ q.rows, x.peer < 2^16 ∧ ScoreDelivery.Valid (charge q.cfg x)

def Header (read : Word → Word) (arg : Word) (q : Request) :=
  read arg = word q.cfg.topic ∧ read (arg+8) = word q.rows.length

def Peers (read : Word → Word) : Word → List Delivery → Prop
  | _, [] => True
  | cursor, x::xs => read cursor = word x.peer ∧ Peers read (cursor+2) xs

end Libp2p.ScoreValid
