import Reference.GSAlloc
import Reference.PBHead
import Reference.PBSize

namespace Libp2p.GSRpc

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := GSAlloc.word

structure Request where
  heap : GSAlloc.Request
  length : Word
  field : Word

def code (w : Word) := (VarintPut.reference (UInt64.ofBitVec w)).map UInt8.toBitVec
def size (q : Request) := PBSize.size (UInt64.ofBitVec q.field) (UInt64.ofBitVec q.length)
def body (q : Request) := word (size q)
def tag (q : Request) := PBHead.callerKey q.field
def header (q : Request) := code (body q) ++
  (PBHead.wire (UInt64.ofBitVec q.field) (UInt64.ofBitVec q.length)).map UInt8.toBitVec
def total (q : Request) := size q + (code (body q)).length
def chunk (q : Request) := ((GSAlloc.reference q.heap).head?.map Prod.snd).getD 0
def start (p : Word) (q : Request) := p + (chunk q + 24)
def place (q : Request) := if chunk q = 0 then 0 else chunk q + 24 + word (header q).length

def emit {M : Type} (write : M → Word → Byte → M) (p : Word) (m : M) : List Byte → M
  | [] => m
  | x::xs => emit write (p+1) (write m p x) xs

def prepare {M : Type} (store : M → Word → Word → M) (a : Word) (q : Request) (m : M) :=
  store (store m (a+32) (body q)) (a+8) (word (total q))

def encode {M : Type} (write : M → Word → Byte → M) (p : Word) (q : Request) (m : M) :=
  if chunk q = 0 then m else emit write (start p q) m (header q)

def reference {M : Type} (store : M → Word → Word → M) (write : M → Word → Byte → M)
    (marshal : M → M) (p a : Word) (q : Request) (m : M) :=
  let ready := marshal (prepare store a q m)
  let allocated := GSAlloc.expected store p a q.heap ready
  store (encode write p q allocated) (a+8) (place q)

end Libp2p.GSRpc
