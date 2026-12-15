import Reference.PBHead

namespace Libp2p.PBBytes

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

structure Request where
  field : UInt64
  bytes : List Byte
  src : Nat
  dst : Nat

def Request.count (q : Request) := q.bytes.length
def Request.key (q : Request) := (q.field.toBitVec <<< 3) + 2
def Request.value (q : Request) := word q.count

def reference (q : Request) : List Byte :=
  (EthLib.Networking.Encoding.Protobuf.encodeRecord
    ⟨q.field.toNat, .len ⟨(q.bytes.map UInt8.ofBitVec).toArray⟩⟩).map UInt8.toBitVec

def wire (v : Word) : List Byte := (VarintPut.reference (UInt64.ofBitVec v)).map UInt8.toBitVec
def Request.total (q : Request) := (wire q.key).length + (wire q.value).length + q.count
def address (a : Word) (i : Nat) := a + word i
def source (a : Word) (q : Request) := address a q.src
def dest (a : Word) (q : Request) := address a q.dst

def emit {M : Type} (put : M → Word → Byte → M) (a : Word) (m : M) : List Byte → M
  | [] => m
  | x::xs => emit put (a+1) (put m a x) xs

def resultLayout {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (dst out : Word) (q : Request) (m : M) :=
  store (emit put (dest dst q) m (reference q)) out (word (reference q).length)

end Libp2p.PBBytes
