import Reference.StreamQueue
import Requirements.GSAlloc

namespace Libp2p.StreamQueue

def slot (p : Word) (q : Request) := p+word q.stream
def link (p : Word) (q : Request) := p+word q.link
def dst (p : Word) (q : Request) := p+q.offset+24

structure Valid (q : Request) : Prop where
  heap : GSAlloc.Valid q.heap
  count : q.heap.bytes = q.count
  slot : 2008 ≤ q.stream ∧ q.stream % 8 = 0 ∧ q.stream+368 ≤ q.heap.start
  pending : q.pending + q.count < 2^64
  empty : q.tail = none → q.pending = 0
  live : ∀ t, q.tail = some t → q.heap.start+16 ≤ t ∧ t % 8 = 0 ∧ t+24 ≤ q.heap.extent ∧
    ∀ k pos, GSAlloc.Available q.heap k pos →
      t+24 ≤ q.heap.start+pos ∨ q.heap.start+pos+2^k ≤ t-16

structure Metadata (load : Word → Word) (p a : Word) (q : Request) : Prop where
  initial : load a = 0
  count : load (a+8) = word q.count
  stream : load (a+16) = word q.stream
  tail : load (slot p q+96) = GSAlloc.link q.tail
  pending : load (slot p q+104) = word q.pending

def Bytes (p : Word) (n : Nat) (a : Word) := ∃ j < n, a = p + word j
def Clear (P : Word → Prop) (x : Word) (n : Nat) := ∀ j < n, ¬ P (x+word j)
def HeapByte (p : Word) (q : Request) (a : Word) :=
  ∃ i v, (some i,v) ∈ GSAlloc.reference q.heap ∧ Bytes (p+word i) 8 a
def Allocated (p arg : Word) (q : Request) (a : Word) :=
  Bytes arg 8 a ∨ HeapByte p q a
def Writes (p arg : Word) (q : Request) (a : Word) :=
  Allocated p arg q a ∨ (q.offset ≠ 0 ∧
    (Bytes (link p q) 8 a ∨ Bytes (slot p q+96) 8 a ∨ Bytes (slot p q+104) 8 a ∨
      Bytes (dst p q) q.count a))

def Sufficient (q : Request) := q.count = 0 ∨ ∃ k pos, GSAlloc.Available q.heap k pos
def Correct (q : Request) :=
  (status q = 0 ↔ Sufficient q) ∧
  (status q ≠ 0 → status q = 1 ∧ GSAlloc.reference q.heap = [(none,0)]) ∧
  (q.offset ≠ 0 → q.offset.toNat + 24 + q.count ≤ q.heap.extent)

end Libp2p.StreamQueue
