import Reference.GossipOutReady
import Requirements.GSSendExt
import Requirements.GSSendSub

namespace Libp2p.GossipOutReady

def Topics : Word → List Entry → Prop
  | _, [] => True
  | cursor, x::xs => x.sub.topic = cursor ∧ Topics (cursor+456) xs

structure Valid (q : Request) : Prop where
  count : q.rows.length ≤ 4096
  table : 2048 ≤ q.start.toNat ∧ q.start.toNat % 8 = 0 ∧
    q.start.toNat + 456 * q.rows.length ≤ q.size ∧ q.size < 2^64
  peer : 2048 ≤ q.peer.toNat ∧ q.peer.toNat % 8 = 0 ∧ q.peer.toNat + 184 ≤ q.size
  version : (q.v13 → q.v12) ∧ q.protocol ≤ q.v12.toNat + q.v13.toNat
  topics : Topics q.start q.rows
  extension : advertise q ≠ 0 → word q.ext.push.peer = q.peer ∧
    q.ext.heap.extent = q.size ∧ GSSendExt.Valid q.ext
  slots : ∀ x ∈ q.rows, word x.sub.push.peer = q.peer ∧ x.sub.subscribe = true ∧
    x.sub.heap.extent = q.size ∧ (decision x ≠ 0 → GSSendSub.Valid x.sub)

def Header (read : Word → Word) (arg : Word) (q : Request) :=
  read arg = q.start ∧ read (arg+8) = word q.rows.length ∧ read (arg+16) = q.peer ∧
  read (arg+24) = mask q ∧ read (arg+32) = advertise q

def Outcome (q : Request) :=
  (advertise q ≠ 0 → GSSendExt.Outcome q.ext ∧ word q.ext.push.peer = q.peer) ∧
  ∀ x ∈ q.rows, (decision x ≠ 0 ↔ x.used = true ∧ x.sub.flags.getLsbD 0 = true) ∧
    (decision x ≠ 0 → GSSendSub.Outcome x.sub ∧ word x.sub.push.peer = q.peer ∧ x.sub.subscribe = true)

end Libp2p.GossipOutReady
