import Reference.HeapFree

namespace Libp2p.ChunkTake

abbrev Word := HeapFree.Word
abbrev Byte := BitVec 8
abbrev word := HeapFree.word

/-- Public metadata of the queue head and the selected transport range. -/
structure Request where
  heap : HeapFree.Request
  slot : Nat
  length : Word
  sent : Word
  queued : Word
  next : Word
  limit : Word
  shift : Nat

def stream (p : Word) (q : Request) := p + word q.slot
def chunk (p : Word) (q : Request) := p + q.heap.offset
def source (p : Word) (q : Request) := chunk p q + 24 + q.sent
def dest (d : Word) (q : Request) := d + word q.shift
def remaining (q : Request) := q.length - q.sent
def count (q : Request) := if remaining q < q.limit then remaining q else q.limit
def complete (q : Request) : Prop := q.sent + count q = q.length
instance (q : Request) : Decidable (complete q) := by unfold complete; infer_instance

def copy {M : Type} (read : Word → Byte) (write : M → Word → Byte → M)
    (src dst : Word) (m : M) : Nat → M
  | 0 => m
  | n+1 => copy read write (src+1) (dst+1) (write m dst (read src)) n

def advance {M : Type} (store : M → Word → Word → M) (p a : Word) (q : Request) (m : M) :=
  let receipt := store m (a+8) (count q)
  let sent := store receipt (chunk p q+16) (q.sent+count q)
  store sent (stream p q+104) (q.queued-count q)

def detach {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let head := store m (stream p q+88) q.next
  if q.next = -1 then store head (stream p q+96) q.next else head

/-- The exact prefix is copied before the chunk can rejoin the free list. -/
def reference {M : Type} (read : Word → Byte) (write : M → Word → Byte → M)
    (store : M → Word → Word → M) (marshal : M → M) (p a d : Word) (q : Request) (m : M) :=
  let out := copy read write (source p q) (dest d q) m (count q).toNat
  let moved := advance store p a q out
  if complete q then HeapFree.expected store p q.heap (marshal (detach store p q moved))
  else moved

end Libp2p.ChunkTake
