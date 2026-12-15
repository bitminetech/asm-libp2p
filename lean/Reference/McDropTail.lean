import Reference.McTail
import Reference.HeapFree
import Reference.IdxDel

namespace Libp2p.McDropTail

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Cell := IdxDel.Cell

structure Request where
  heap : HeapFree.Request
  del : IdxDel.Request
  entries : Nat
  index : Nat
  capacity : Nat
  head : Nat
  used : Nat

def row (q : Request) := q.entries + q.del.target.index * q.del.stride
def flag (p : Word) (q : Request) := p + word (row q) + 72
def count (p : Word) := p + 1552
def table (p : Word) (q : Request) := p + word q.entries
def cells (p : Word) (q : Request) := p + word q.index

def retireRow {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  store (store m (flag p q) 0) (count p) (word (q.used-1))

/-- Stack effects at the two call sites depend on the ABI. -/
def reference {M : Type} (q : Request) (store : M → Word → Word → M)
    (putCell : M → Word → Cell → M) (p : Word) (enterFree enterDelete : M → M) (m : M) :=
  if q.used = 0 then m else
    let released := HeapFree.expected store p q.heap (enterFree m)
    let updated := retireRow store p q released
    IdxDel.reference q.del putCell (cells p q) (enterDelete updated)

end Libp2p.McDropTail
