import Reference.IdxDel
import Reference.SeenTail

namespace Libp2p.SeenDropTail

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Cell := IdxDel.Cell

structure Request where
  del : IdxDel.Request
  head : Nat
  used : Nat
  capacity : Nat

def oldest (q : Request) := (q.head + q.capacity - q.used) % q.capacity

def reference {M : Type} (q : Request) (store : M → Word → Cell → M)
    (write : M → Word → Word → M) (index count : Word) (m : M) :=
  if q.used = 0 then m else
    IdxDel.reference q.del store index (write m count (word (q.used-1)))

end Libp2p.SeenDropTail
