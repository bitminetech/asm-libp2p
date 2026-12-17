import Reference.McDropTail
import Reference.IdxAdd

namespace Libp2p.McPut

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Cell := BitVec 32

structure Request where
  extent : Nat
  entries : Nat
  capacity : Nat
  index : Nat
  head : Nat
  used : Nat
  length : Nat
  id0 : Word
  id1 : Word
  id2 : Word
  id3 : Word
  topic : Word
  payload : Word
  dataLength : Word
  window : Word
  tx : Nat
  heap : HeapFree.Request
  deletion : IdxDel.Request
  cells : IdxAdd.Cells

def bytes (v : Word) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((v >>> (8*i)).toNat)
def key (q : Request) := bytes q.id0 ++ bytes q.id1 ++ bytes q.id2 ++ bytes q.id3

def full (q : Request) := q.used = q.capacity
def wraps (q : Request) := q.head+1 = q.capacity
instance (q : Request) : Decidable (full q) := by unfold full; infer_instance
instance (q : Request) : Decidable (wraps q) := by unfold wraps; infer_instance
def nextHead (q : Request) := if wraps q then 0 else q.head+1
def remaining (q : Request) := if full q then q.used-1 else q.used
def stride (q : Request) := 80 + 8*q.tx
def position (q : Request) := q.entries + q.head * stride q
def dropRequest (q : Request) : McDropTail.Request :=
  ⟨q.heap,q.deletion,q.entries,q.index,q.capacity,q.head,q.used⟩
def insert (q : Request) : IdxAdd.Request :=
  ⟨2*q.capacity, Hash.digest ((key q).take q.length), q.head⟩

def indexBase (p : Word) (q : Request) := p + word q.index
def row (p : Word) (q : Request) := p + word (position q)
def cursor (p : Word) (q : Request) (i : Nat) := row p q + word (80 + 8*i)

def evict {M : Type} (store : M → Word → Cell → M) (write : M → Word → Word → M)
    (save free del : M → M) (p : Word) (q : Request) (m : M) :=
  if full q then McDropTail.reference (dropRequest q) write store p free del (save m) else m

/-- Probe the index as it stands after eviction. -/
def addIndex {M : Type} (store : M → Word → Cell → M) (p : Word) (q : Request) (m : M) :=
  let i := IdxAdd.target (insert q) q.cells
  store m (indexBase p q + word (i*4)) (IdxAdd.reference (insert q) q.cells i)

def fill {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let r := row p q
  let m := write (write m r (word q.length)) (r+8) q.id0
  let m := write (write m (r+16) q.id1) (r+24) q.id2
  let m := write (write m (r+32) q.id3) (r+40) q.topic
  let m := write (write m (r+48) q.payload) (r+56) q.dataLength
  write (write m (r+64) q.window) (r+72) 1

/-- The transmit counters occupy two bits per peer, rounded up to full words. -/
def clear {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) : Nat → M
  | 0 => m
  | i+1 => write (clear write p q m i) (cursor p q i) 0

def publish {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  write (write m (p+1544) (word (nextHead q))) (p+1552) (word (remaining q+1))

def reference {M : Type} (store : M → Word → Cell → M) (write : M → Word → Word → M)
    (saveDrop free del saveInsert : M → M) (p : Word) (q : Request) (m : M) :=
  let m := evict store write saveDrop free del p q m
  let m := addIndex store p q (saveInsert m)
  publish write p q (clear write p q (fill write p q m) q.tx)

end Libp2p.McPut
