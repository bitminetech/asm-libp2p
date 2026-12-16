import Reference.ChunkTake
import Requirements.HeapFree

namespace Libp2p.ChunkTake

structure Valid (q : Request) : Prop where
  heap : HeapFree.Valid q.heap
  lower : 2008 ≤ q.slot
  aligned : q.slot % 8 = 0
  upper : q.slot + 368 ≤ q.heap.start
  allocation : ∃ b, q.heap.block = some b ∧ 40 + q.length.toNat ≤ b.size
  unsent : q.sent ≤ q.length
  queued : q.length.toNat - q.sent.toNat ≤ q.queued.toNat
  shift : q.shift < 8
  metadata : ∀ x ∈ HeapFree.inputFields q.heap, x.1 ≠ q.heap.offset.toNat + 16 ∧
    (x.1 < 2008 ∨ q.heap.start ≤ x.1)

structure Inputs (load : Word → Word) (p a : Word) (q : Request) : Prop where
  heap : HeapFree.Inputs load p a q.heap
  limit : load (a+8) = q.limit
  slot : load (a+16) = word q.slot
  shift : load (a+24) = word q.shift
  head : load (stream p q+88) = q.heap.offset
  queued : load (stream p q+104) = q.queued
  next : load (chunk p q) = q.next
  length : load (chunk p q+8) = q.length
  sent : load (chunk p q+16) = q.sent

def payloadTrace {α : Type} (step : Word → Word → List α) (src dst : Word) : Nat → List α
  | 0 => []
  | n+1 => step src dst ++ payloadTrace step (src+1) (dst+1) n

def Outcome (q : Request) :=
  (count q).toNat = min (q.length.toNat - q.sent.toNat) q.limit.toNat ∧
  (count q).toNat ≤ q.queued.toNat ∧ q.sent.toNat + (count q).toNat ≤ q.length.toNat ∧
  (complete q ↔ q.length.toNat - q.sent.toNat ≤ q.limit.toNat)

end Libp2p.ChunkTake
