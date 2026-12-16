import Reference.SeenDropTail

namespace Libp2p.SeenExpire

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Cell := IdxDel.Cell

structure Config where
  head : Nat
  capacity : Nat
  now : Word
  ttl : Word

/-- Oldest first. Each probe cluster describes the index after earlier removals. -/
structure Row where
  stamp : Word
  del : IdxDel.Request

structure Request where
  cfg : Config
  rows : List Row

def dropRequest (c : Config) (r : Row) (rs : List Row) : SeenDropTail.Request :=
  ⟨r.del, c.head, rs.length + 1, c.capacity⟩

def expired (c : Config) (r : Row) := decide (r.stamp + c.ttl ≤ c.now)

def timestamp (table : Word) (r : Row) :=
  table + word (r.del.target.index * SeenTail.entryBytes) + 40

def prepare {M : Type} (write : M → Word → Word → M) (arg : Word) (r : Row) (m : M) :=
  write m (arg+8) (word r.del.target.index)

def evict {M : Type} (c : Config) (store : M → Word → Cell → M)
    (write : M → Word → Word → M) (save : M → M) (index arg count : Word)
    (r : Row) (rs : List Row) (m : M) :=
  SeenDropTail.reference (dropRequest c r rs) store write index count
    (save (prepare write arg r m))

/-- The first unexpired row stops the scan. Timestamps use the protocol's
    unsigned word arithmetic, including wrapping addition. -/
def reference {M : Type} (c : Config) (store : M → Word → Cell → M)
    (write : M → Word → Word → M) (save : M → M) (index arg count : Word) :
    List Row → M → M
  | [], m => m
  | r :: rs, m =>
    if expired c r then
      reference c store write save index arg count rs
        (evict c store write save index arg count r rs m)
    else m

end Libp2p.SeenExpire
