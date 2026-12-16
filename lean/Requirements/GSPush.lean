import Reference.GSPush
import Requirements.HeapFree

namespace Libp2p.GSPush

structure Valid (q : Request) : Prop where
  heap : HeapFree.Valid q.heap
  lower : 2008 ≤ q.peer
  aligned : q.peer % 8 = 0
  upper : q.peer + 184 ≤ q.heap.start
  allocation : ∃ b, q.heap.block = some b ∧ 40 + q.length.toNat ≤ b.size
  table : ready q → 2008 ≤ q.table ∧ q.table % 8 = 0 ∧ slot q + 368 ≤ q.peer
  capacity : accept q → q.queued.toNat + q.length.toNat < 2^64
  previous : accept q → q.tail ≠ -1 → q.heap.start + 16 ≤ q.tail.toNat ∧
    HeapFree.Slot q.heap q.tail.toNat ∧ q.tail ≠ q.heap.offset

structure Inputs (load : Word → Word) (p a : Word) (q : Request) : Prop where
  heap : HeapFree.Inputs load p a q.heap
  peer : load (a+8) = word q.peer
  tag : load (record p q) = q.tag
  flags : load (record p q+72) = q.flags
  outbound : load (record p q+80) = q.outbound
  table : ready q → load (p+1312) = word q.table
  queued : ready q → load (stream p q+104) = q.queued
  limit : ready q → load (p+720) = q.limit
  tail : accept q → load (stream p q+96) = q.tail
  length : accept q → load (chunk p q+8) = q.length

end Libp2p.GSPush
