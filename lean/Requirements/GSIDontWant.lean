import Reference.GSIDontWant
import Requirements.GSSendIds

namespace Libp2p.GSIDontWant

def Peers (q : Request) : Word → List Entry → Prop
  | _, [] => True
  | a, x::xs => word x.packet.push.peer = a ∧ x.packet.heap.extent = q.size ∧
    (active q → eligible q a x → x.packet.parts = parts q ∧ GSSendIds.Valid x.packet) ∧
    Peers q (a+184) xs

structure Valid (q : Request) : Prop where
  count : q.rows.length ≤ 65535
  extent : 2048 ≤ q.size ∧ q.size < 2^64
  slots : 2048 ≤ q.start.toNat ∧ q.start.toNat % 8 = 0 ∧
    q.start.toNat + 184 * q.rows.length ≤ q.size
  sender : ∃ i, i < q.rows.length ∧ q.sender = q.start + word (184 * i)
  topic : q.topic < q.topics ∧ q.topics ≤ 65535
  table : 2048 ≤ q.table ∧ q.table % 8 = 0 ∧
    q.table + 64 * q.topics * q.rows.length ≤ q.size
  first : q.first = word (q.table + 64*q.topic)
  stride : q.stride = word (64*q.topics)
  id : 1 ≤ q.id.length ∧ q.id.length ≤ 32 ∧ q.offset ≠ 0 ∧
    q.offset.toNat + q.id.length ≤ q.size
  peers : Peers q q.start q.rows

def Header (read : Word → Word) (p arg : Word) (q : Request) :=
  read (p+1168) = q.threshold ∧ read arg = q.length ∧
  read (p+1328) = q.start ∧ read (p+1336) = word q.rows.length ∧
  read (arg+16) = q.first ∧ read (arg+8) = q.sender ∧ read (arg+24) = q.stride ∧
  read (arg+32) = mask q ∧ read (p+1216) = q.enabled ∧ read (p+1352) = word q.topics ∧
  read (p+1360) = word q.table ∧ read (p + read (p+1344) + word (456*q.topic) + 8) = q.topicFlags

def Row (read : Word → Word) (p a d : Word) (x : Entry) :=
  read (p+a) = x.packet.push.tag ∧ read (p+a+72) = x.packet.push.flags ∧
  read (p+a+80) = x.packet.push.outbound ∧ read (p+d) = x.membership

def intended (q : Request) (a : Word) (x : Entry) : Prop :=
  a ≠ q.sender ∧ GsReady.reference (x.packet.push.tag.extractLsb' 32 32)
    x.packet.push.flags x.packet.push.outbound = 1 ∧
  x.packet.push.flags.getLsbD 3 = true ∧ x.membership &&& 3 = 3 ∧
  SendsPartial.result q.enabled x.packet.push.flags x.membership q.topicFlags = 0

def Outcome (q : Request) := ∀ x ∈ q.rows,
  (eligible q (word x.packet.push.peer) x ↔ intended q (word x.packet.push.peer) x) ∧
  (active q → intended q (word x.packet.push.peer) x →
    x.packet.parts = parts q ∧ GSSendIds.Outcome x.packet)

end Libp2p.GSIDontWant
