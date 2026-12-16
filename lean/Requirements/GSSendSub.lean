import Reference.GSSendSub
import Requirements.GSRpc
import Requirements.GSPush

namespace Libp2p.GSSendSub

structure Valid (q : Request) : Prop where
  limit : q.name.length ≤ 256
  topic : 2048 ≤ q.topic.toNat ∧ q.topic.toNat + 456 ≤ q.heap.start ∧ q.topic.toNat % 8 = 0
  reserve : GSRpc.Valid (rpc q)
  publish : place q ≠ 0 → GSPush.Valid q.push
  extent : q.push.heap.extent = q.heap.extent
  start : q.push.heap.start = q.heap.start
  offset : place q ≠ 0 → q.push.heap.offset = GSRpc.chunk (rpc q)
  length : place q ≠ 0 → q.push.length = word (GSRpc.total (rpc q))

structure Inputs (load : Word → Word) (p a : Word) (q : Request) : Prop where
  flags : load (topicSlot p q+8) = q.flags
  subscribe : load (a+56) = inner q
  wantsBit : load (a+64) = flag (wants q)
  sendsBit : load (a+72) = flag (sends q)
  topic : load (a+48) = q.topic
  count : load (topicSlot p q+16) = count q
  peer : load (a+40) = word q.push.peer
  start : load (p+1464) = word q.heap.start
  capacity : load (p+1472) = word q.heap.capacity
  used : load (p+1976) = word q.heap.used
  first : ∀ k, 6 ≤ k → k ≤ q.heap.top → load (p+word (GSAlloc.head k)) = GSAlloc.link (q.heap.first k)
  next : ∀ k, 6 ≤ k → k ≤ q.heap.top → ∀ pos, q.heap.first k = some pos →
    load (p+word (q.heap.start+pos+8)) = GSAlloc.link (q.heap.next pos)

def Name (read : Word → Byte) (p : Word) (q : Request) :=
  ∀ i (h : i < q.name.length), read (source p q + word i) = q.name[i]

def Outcome (q : Request) :=
  payload q = 8 :: (GSRpc.code (inner q) ++ 18 :: (GSRpc.code (count q) ++ (q.name ++ extras q))) ∧
  GSRpc.Outcome (rpc q) ∧ (place q ≠ 0 →
    (place q).toNat + (payload q).length ≤ q.heap.extent ∧
    q.push.length = word ((GSRpc.header (rpc q)).length + (payload q).length) ∧
    q.push.heap.offset = GSRpc.chunk (rpc q))

structure Metadata (load : Word → Word) (p : Word) (q : GSPush.Request) : Prop where
  heap : HeapFree.Holds load p (HeapFree.inputFields q.heap)
  tag : load (GSPush.record p q) = q.tag
  flags : load (GSPush.record p q+72) = q.flags
  outbound : load (GSPush.record p q+80) = q.outbound
  table : GSPush.ready q → load (p+1312) = word q.table
  queued : GSPush.ready q → load (GSPush.stream p q+104) = q.queued
  limit : GSPush.ready q → load (p+720) = q.limit
  tail : GSPush.accept q → load (GSPush.stream p q+96) = q.tail
  length : GSPush.accept q → load (GSPush.chunk p q+8) = q.length

end Libp2p.GSSendSub
