import Reference.SeenDropTail
import Reference.IdxAdd

namespace Libp2p.SeenAdd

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
  now : Word
  status : Word
  topic : Word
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
def dropRequest (q : Request) : SeenDropTail.Request :=
  ⟨q.deletion, q.head, q.used, q.capacity⟩
def insert (q : Request) : IdxAdd.Request :=
  ⟨2*q.capacity, Hash.digest ((key q).take q.length), q.head⟩

def indexBase (p : Word) (q : Request) := p + word q.index
def table (p : Word) (q : Request) := p + word q.entries
def row (p : Word) (q : Request) := p + (word q.head * 96 + word q.entries)

def evict {M : Type} (store : M → Word → Cell → M) (write : M → Word → Word → M)
    (p : Word) (q : Request) (m : M) :=
  if full q then SeenDropTail.reference (dropRequest q) store write (indexBase p q) (p+1536) m else m

/-- Probe the index as it stands after eviction. -/
def addIndex {M : Type} (store : M → Word → Cell → M) (p : Word) (q : Request) (m : M) :=
  let i := IdxAdd.target (insert q) q.cells
  store m (indexBase p q + word (i*4)) (IdxAdd.reference (insert q) q.cells i)

def fill {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let r := row p q
  let m := write (write m r (word q.length)) (r+8) q.id0
  let m := write (write m (r+16) q.id1) (r+24) q.id2
  let m := write (write m (r+32) q.id3) (r+40) q.now
  let m := write (write m (r+48) q.status) (r+64) q.topic
  let m := write (write m (r+56) 0) (r+72) 0
  write (write m (r+80) 0) (r+88) 0

def publish {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  write (write m (p+1528) (word (nextHead q))) (p+1536) (word (remaining q+1))

def reference {M : Type} (store : M → Word → Cell → M) (write : M → Word → Word → M)
    (saveDrop saveInsert : M → M) (p out : Word) (q : Request) (m : M) :=
  let m := evict store write p q (if full q then saveDrop m else m)
  let m := addIndex store p q (saveInsert m)
  publish write p q (fill write p q (write m out (word q.head)))

end Libp2p.SeenAdd
