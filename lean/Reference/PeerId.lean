import EthLib.Networking.Encoding.Protobuf

namespace Libp2p.PeerId

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- The backing allocation starts at an eight-byte boundary. Only the specified slice is used. -/
structure Request where
  offset : Nat
  bytes : List Byte

def Request.count (q : Request) := q.bytes.length
def Request.length (q : Request) := q.count
def Request.span (q : Request) := q.offset + q.count
def Request.width (_q : Request) := 6
def Request.total (q : Request) := q.length + q.width
def Request.kind (q : Request) : Nat := if q.count = 32 then 1 else 2
def Request.payload (q : Request) (i : Nat) : Byte := q.bytes[i]?.getD 0

structure Valid (q : Request) : Prop where
  offset : q.offset < 8
  size : q.count = 32 ∨ q.count = 33

open EthLib.Networking.Encoding

def publicKey (q : Request) : List UInt8 :=
  Protobuf.encodeRecord ⟨1, .varint (UInt64.ofNat q.kind)⟩ ++
  Protobuf.encodeRecord ⟨2, .len ⟨(q.bytes.map UInt8.ofBitVec).toArray⟩⟩

/-- Both supported encodings fit the 42-byte inline-key limit. -/
def reference (q : Request) : List Byte :=
  (Varint.encode 0 ++ Varint.encode (UInt64.ofNat (publicKey q).length) ++ publicKey q).map UInt8.toBitVec

def source (src : Word) (q : Request) := src + BitVec.ofNat 64 q.offset
def dest (dst : Word) (q : Request) := dst + BitVec.ofNat 64 (8 + q.width)
def displacement (i : Nat) := BitVec.ofNat 64 i

def fill {M : Type} (q : Request) (put : M → Word → Byte → M)
    (p : Word) (i : Nat) (m : M) : Nat → M
  | 0 => m
  | n+1 => fill q put p (i+1) (put m (p + displacement i) (q.payload i)) n

def prefixBytes (q : Request) : List Byte :=
  [0, BitVec.ofNat 8 (q.count + 4), 8, BitVec.ofNat 8 q.kind, 18, BitVec.ofNat 8 q.count]

def writeHeader {M : Type} (put : M → Word → Byte → M) (dst : Word) (xs : List Byte) (m : M) : M :=
  let m := put m (dst + 8) (xs[0]?.getD 0)
  let m := put m (dst + 9) (xs[1]?.getD 0)
  let m := put m (dst + 10) (xs[2]?.getD 0)
  let m := put m (dst + 11) (xs[3]?.getD 0)
  let m := put m (dst + 12) (xs[4]?.getD 0)
  put m (dst + 13) (xs[5]?.getD 0)

def layout {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (dst : Word) (q : Request) (m : M) : M :=
  let head := store (writeHeader put dst (prefixBytes q) m) dst (BitVec.ofNat 64 q.total)
  fill q put (dest dst q) 0 head q.count

def referenceLayout {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (dst : Word) (q : Request) (m : M) : M :=
  let head := store (writeHeader put dst (reference q) m) dst (BitVec.ofNat 64 (reference q).length)
  fill q put (dest dst q) 0 head q.count

def SameLayout (q r : Request) : Prop := q.offset = r.offset ∧ q.count = r.count

end Libp2p.PeerId
