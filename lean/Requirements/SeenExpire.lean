import Reference.SeenExpire
import Requirements.SeenDropTail

namespace Libp2p.SeenExpire

def ValidRows (c : Config) : List Row → Prop
  | [] => True
  | r :: rs => SeenDropTail.Valid (dropRequest c r rs) ∧
    (expired c r = true → IdxDel.Valid r.del ∧ ValidRows c rs)

structure Valid (q : Request) : Prop where
  head : q.cfg.head < q.cfg.capacity
  limit : q.cfg.capacity ≤ SeenArgs.maxCapacity
  used : q.rows.length ≤ q.cfg.capacity
  rows : ValidRows q.cfg q.rows

def Fields (read : Word → Word) (arg : Word) (c : Config) : Prop :=
  read arg = word (2*c.capacity) ∧ read (arg+16) = word SeenTail.entryBytes ∧
  read (arg+24) = word c.head ∧ read (arg+32) = word c.capacity ∧
  read (arg+40) = c.now ∧ read (arg+48) = c.ttl

structure Layout (c : Config) (index arg table count : Word) : Prop where
  aligned : index.toNat % 8 = 0 ∧ arg.toNat % 8 = 0 ∧ table.toNat % 8 = 0 ∧ count.toNat % 8 = 0
  fits : index.toNat + 8*c.capacity ≤ 2^64 ∧ arg.toNat + 56 ≤ 2^64 ∧
    table.toNat + 96*c.capacity ≤ 2^64 ∧ count.toNat + 8 ≤ 2^64
  distinct : List.Pairwise (fun a b : Nat × Nat => a.1+a.2 ≤ b.1 ∨ b.1+b.2 ≤ a.1)
    [(index.toNat,8*c.capacity),(arg.toNat,56),(table.toNat,96*c.capacity),(count.toNat,8)]

end Libp2p.SeenExpire
