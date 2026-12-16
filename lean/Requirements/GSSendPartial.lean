import Reference.GSSendPartial
import Requirements.GSRpc
import Requirements.GSPush

namespace Libp2p.GSSendPartial

def Ordered (xs : List Part) : Prop :=
  xs.map Part.field = [.topic, .group] ∨
  xs.map Part.field = [.topic, .group, .message] ∨
  xs.map Part.field = [.topic, .group, .metadata] ∨
  xs.map Part.field = [.topic, .group, .message, .metadata]

structure Valid (q : Request) : Prop where
  ordered : Ordered q.parts
  optional : ∀ f ∈ q.parts, f.field = .message ∨ f.field = .metadata → f.bytes ≠ []
  extentBound : q.extent < 2^64
  within : ∀ f ∈ q.parts, f.offset.toNat + f.bytes.length ≤ q.extent
  limit : ∀ f ∈ q.parts, f.bytes.length ≤ 2^30
  reserve : GSRpc.Valid (rpc q)
  publish : place q ≠ 0 → GSPush.Valid q.push
  extent : q.push.heap.extent = q.heap.extent
  start : q.push.heap.start = q.heap.start
  offset : place q ≠ 0 → q.push.heap.offset = GSRpc.chunk (rpc q)
  length : place q ≠ 0 → q.push.length = word (GSRpc.total (rpc q))

def Descriptors (load : Word → Word) (a : Word) : List Part → Prop
  | [] => load (a+48) = 0
  | f :: fs => load (a+48) = f.tag ∧ load (a+56) = f.size ∧ load (a+64) = f.offset ∧
      Descriptors load (a+24) fs

structure Inputs (load : Word → Word) (p a : Word) (q : Request) : Prop where
  desc : Descriptors load a q.parts
  peer : load (a+40) = word q.push.peer
  start : load (p+1464) = word q.heap.start
  capacity : load (p+1472) = word q.heap.capacity
  used : load (p+1976) = word q.heap.used
  first : ∀ k, 6 ≤ k → k ≤ q.heap.top → load (p+word (GSAlloc.head k)) = GSAlloc.link (q.heap.first k)
  next : ∀ k, 6 ≤ k → k ≤ q.heap.top → ∀ pos, q.heap.first k = some pos →
    load (p+word (q.heap.start+pos+8)) = GSAlloc.link (q.heap.next pos)

def Content (read : Word → Byte) (event : Word) (q : Request) :=
  ∀ f ∈ q.parts, ∀ i (h : i < f.bytes.length), read (event + f.offset + word i) = f.bytes[i]

def wirePart (f : Part) := f.tag.truncate 8 :: (GSRpc.code f.size ++ f.bytes)

def Outcome (q : Request) :=
  payload q = q.parts.flatMap wirePart ∧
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

end Libp2p.GSSendPartial
