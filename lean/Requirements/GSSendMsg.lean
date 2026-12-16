import Reference.GSSendMsg
import Requirements.GSRpc
import Requirements.GSPush

namespace Libp2p.GSSendMsg

structure Valid (q : Request) : Prop where
  limit : q.name.length ≤ 256
  dataLimit : q.content.length ≤ 2^30
  sourceSpan : q.dataOff.toNat + q.content.length ≤ q.heap.extent
  disjoint : place q ≠ 0 → q.dataOff.toNat + q.content.length ≤ (place q).toNat ∨
    (place q).toNat + (payload q).length ≤ q.dataOff.toNat
  topic : 2048 ≤ q.topic.toNat ∧ q.topic.toNat + 456 ≤ q.heap.start ∧ q.topic.toNat % 8 = 0
  reserve : GSRpc.Valid (rpc q)
  publish : place q ≠ 0 → GSPush.Valid q.push
  extent : q.push.heap.extent = q.heap.extent
  start : q.push.heap.start = q.heap.start
  offset : place q ≠ 0 → q.push.heap.offset = GSRpc.chunk (rpc q)
  length : place q ≠ 0 → q.push.length = word (GSRpc.total (rpc q))

structure Inputs (load : Word → Word) (p a : Word) (q : Request) : Prop where
  dataLen : load (a+56) = inner q
  dataStart : load (a+64) = q.dataOff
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

def Content (read : Word → Byte) (p : Word) (q : Request) :=
  ∀ i (h : i < q.content.length), read (dataPtr p q + word i) = q.content[i]

def Outcome (q : Request) :=
  payload q = 18 :: (GSRpc.code (inner q) ++ (q.content ++ 34 :: (GSRpc.code (count q) ++ q.name))) ∧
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

end Libp2p.GSSendMsg
