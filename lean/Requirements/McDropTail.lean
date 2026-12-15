import Reference.McDropTail
import Requirements.IdxDel
import Requirements.HeapFree

namespace Libp2p.McDropTail

structure Valid (q : Request) : Prop where
  ring : McTail.Layout q.heap.start q.entries q.capacity q.index q.del.stride q.head q.used
  heap : HeapFree.Valid q.heap
  slots : q.del.slots = 2*q.capacity
  selected : q.used ≠ 0 → q.del.target.index = McTail.tailIndex q.capacity q.head q.used
  present : q.used ≠ 0 → ∃ x ∈ q.del.entries, x.index = q.del.target.index

def Metadata (load : Word → Word) (p a : Word) (q : Request) :=
  load (count p) = word q.used ∧ (q.used ≠ 0 →
    load (a+32) = word (row q) ∧ load (p+1392) = word q.entries ∧
    load (p+1408) = word q.index ∧ load (p+word (row q)+48) = q.heap.offset ∧
    load (flag p q) = 1)


def Byte (p : Word) (n : Nat) (a : Word) := ∃ j < n, a = p + word j

def HeapByte (p : Word) (q : Request) (a : Word) :=
  ∃ x ∈ HeapFree.reference q.heap, Byte (p + word x.1) 8 a

def Changed (p : Word) (q : Request) (a : Word) :=
  HeapByte p q a ∨ Byte (flag p q) 8 a ∨ Byte (count p) 8 a

def Clear (P : Word → Prop) (x : Word) (n : Nat) := ∀ j < n, ¬ P (x+word j)

/-- Separation of the three deletion inputs from the earlier writes. Only
the first 40 bytes of a row are key data. The live word is at byte 72. -/
structure DisjointData (p a : Word) (q : Request) (P : Word → Prop) : Prop where
  header : ∀ i < 3, Clear P (a + 8 + word (i*8)) 8
  slot : ∀ i < q.del.slots, Clear P (IdxDel.cell (cells p q) i) 4
  rows : ∀ e ∈ q.del.target :: q.del.entries,
    Clear P (IdxDel.row (table p q) q.del e) 40

end Libp2p.McDropTail
