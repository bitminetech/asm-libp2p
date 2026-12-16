import Reference.McDropTail

namespace Libp2p.McShift

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Cell := IdxDel.Cell

structure Config where
  head : Nat
  capacity : Nat
  entries : Nat
  stride : Nat
  index : Nat
  extent : Nat
  now : Word
  ttl : Word

structure Row where
  stamp : Word
  heap : HeapFree.Request
  del : IdxDel.Request

structure Request where
  cfg : Config
  rows : List Row

def dropRequest (c : Config) (r : Row) (rs : List Row) : McDropTail.Request :=
  ⟨r.heap,r.del,c.entries,c.index,c.capacity,c.head,rs.length+1⟩

def expired (c : Config) (r : Row) := decide (r.stamp + c.ttl ≤ c.now)

def offset (c : Config) (r : Row) := word (c.entries + r.del.target.index * c.stride)

/-- Only private stack words are used to pass the deletion request. -/
def prepare {M : Type} (write : M → Word → Word → M) (a : Word)
    (c : Config) (r : Row) (m : M) :=
  let m := write m a r.heap.offset
  let m := write m (a+8) (word (2*c.capacity))
  let m := write m (a+16) (word r.del.target.index)
  let m := write m (a+24) (word c.stride)
  write m (a+32) (offset c r)

def evict {M : Type} (c : Config) (write : M → Word → Word → M)
    (cell : M → Word → Cell → M) (state arg : Word) (save free del : M → M)
    (r : Row) (rs : List Row) (m : M) :=
  McDropTail.reference (dropRequest c r rs) write cell state free del
    (save (prepare write arg c r m))

/-- Re-evaluate the oldest window after every removal. A fresh row ends this heartbeat. -/
def reference {M : Type} (c : Config) (write : M → Word → Word → M)
    (cell : M → Word → Cell → M) (state arg : Word) (save free del : M → M) :
    List Row → M → M
  | [], m => m
  | r :: rs, m =>
    if expired c r then
      reference c write cell state arg save free del rs
        (evict c write cell state arg save free del r rs m)
    else m

end Libp2p.McShift
