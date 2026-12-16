import Reference.ScoreRejected
import Requirements.ScoreInvalid

namespace Libp2p.ScoreRejected

structure Valid (q : Request) : Prop where
  sender : 0 < q.rows.length
  count : q.rows.length ≤ 13
  slots : ∀ x ∈ q.rows, x.peer < 2^16 ∧ ScoreInvalid.Valid (charge q.cfg x)

def Header (read : Word → Word) (arg : Word) (q : Request) :=
  read arg = word q.cfg.topic ∧ read (arg+8) = word q.rows.length

def Peers (read : Word → Word) : Word → List Delivery → Prop
  | _, [] => True
  | cursor, x::xs => read cursor = word x.peer ∧ Peers read (cursor+2) xs

end Libp2p.ScoreRejected
