import Reference.GSAnnounce
import Requirements.GSSendSub

namespace Libp2p.GSAnnounce

def Peers : Word → List Entry → Prop
  | _, [] => True
  | cursor, x::xs => word x.push.peer = cursor ∧ Peers (cursor+184) xs

structure Valid (q : Request) : Prop where
  count : q.rows.length ≤ 65535
  table : 2048 ≤ q.start.toNat ∧ q.start.toNat % 8 = 0 ∧
    q.start.toNat + 184 * q.rows.length ≤ q.size ∧ q.size < 2^64
  peers : Peers q.start q.rows
  slots : ∀ x ∈ q.rows, x.topic = q.topic ∧ x.subscribe = q.subscribe ∧ x.flags = q.flags ∧
    x.heap.extent = q.size ∧ (decision x ≠ 0 → GSSendSub.Valid x)

def Header (read : Word → Word) (arg : Word) (q : Request) :=
  read arg = q.start ∧ read (arg+8) = word q.rows.length ∧ read (arg+16) = q.topic ∧
  read (arg+24) = GSSendSub.flag q.subscribe ∧
  read (arg+32) = GSSendSub.flag (q.subscribe && q.flags.getLsbD 2) ∧
  read (arg+40) = GSSendSub.flag (q.subscribe && q.flags.getLsbD 3)

def Outcome (q : Request) := ∀ x ∈ q.rows,
  (decision x ≠ 0 ↔ GSPush.ready x.push) ∧
  (decision x ≠ 0 → GSSendSub.Outcome x ∧ x.topic = q.topic ∧ x.subscribe = q.subscribe)

end Libp2p.GSAnnounce
