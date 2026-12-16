import Reference.GSAlloc
namespace Libp2p.StreamQueue

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

structure Request where
  heap : GSAlloc.Request
  stream : Nat
  tail : Option Nat
  pending : Nat
  bytes : List Byte

def Request.count (q : Request) := q.bytes.length
def Request.link (q : Request) := q.tail.getD (q.stream+88)
def Request.offset (q : Request) : Word :=
  ((GSAlloc.reference q.heap).head?.map Prod.snd).getD 0
def status (q : Request) : Word :=
  if q.count = 0 then 0 else if q.offset = 0 then 1 else 0

def emit {M : Type} (put : M → Word → Byte → M) (a : Word) (m : M) : List Byte → M
  | [] => m
  | x::xs => emit put (a+1) (put m a x) xs

def enqueue {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let n := store m (p+word q.link) q.offset
  let n := store n (p+word q.stream+96) q.offset
  store n (p+word q.stream+104) (word (q.pending+q.count))

def reference {M : Type} (store : M → Word → Word → M) (put : M → Word → Byte → M)
    (p out : Word) (q : Request) (m : M) :=
  if q.count = 0 then m else
  let n := GSAlloc.expected store p out q.heap m
  if q.offset = 0 then n else
  emit put (p+q.offset+24) (enqueue store p q n) q.bytes

end Libp2p.StreamQueue
