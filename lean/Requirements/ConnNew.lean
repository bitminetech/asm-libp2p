import Reference.ConnNew
import Requirements.HeapAlloc

namespace Libp2p.ConnNew

structure Valid (q : Request) : Prop where
  table : AllocSlot.Valid q.table
  layout : q.table.payload = 209
  start : 2008 ≤ q.table.offset
  storage : q.table.offset + AllocSlot.extent q.table ≤ q.heap.start
  heap : HeapAlloc.Valid q.heap
  size : q.heap.bytes = 65552
  flags : q.flags = 0 ∨ q.flags = 1 ∨ q.flags = 1024 ∨ q.flags = 1025
  count : q.live.toNat ≤ q.table.heads.length

structure Inputs (load : Word → Word) (p arg : Word) (q : Request) : Prop where
  flags : load arg = q.flags
  time : load (arg+8) = q.now
  handshake : load (p+704) = q.handshake
  live : load (p+1584) = q.live
  start : load (p+1296) = word q.table.offset
  count : load (p+1304) = word q.table.heads.length
  rows : AllocSlot.Table load p q.table (word q.table.offset) q.table.heads

def Outcome (q : Request) :=
  (slot q = 0 ↔ selection q = none) ∧
  (slot q ≠ 0 → AllocSlot.InTable q.table (slot q) ∧ header q >>> 32 = 1) ∧
  (needsHeap q → HeapAlloc.Outcome q.heap) ∧
  (offset q = 0 ↔ selection q = none ∨ (quic q = 0 ∧ rx q = 0)) ∧
  (offset q ≠ 0 → offset q = slot q)

end Libp2p.ConnNew
