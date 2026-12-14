import Reference.VarintPut

namespace Libp2p.MsProtoPut

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- The backing allocation starts at an eight-byte boundary. Only the specified slice is used. -/
structure Request where
  offset : Nat
  bytes : List Byte

def Request.count (q : Request) := q.bytes.length
def Request.length (q : Request) := q.count + 1
def Request.span (q : Request) := q.offset + q.count
def Request.short (q : Request) : Prop := q.length < 128
instance (q : Request) : Decidable q.short := inferInstanceAs (Decidable (q.length < 128))
def Request.width (q : Request) := if q.short then 1 else 2
def Request.total (q : Request) := q.length + q.width
def Request.payload (q : Request) (i : Nat) : Byte := q.bytes[i]?.getD 0

structure Valid (q : Request) : Prop where
  offset : q.offset < 8
  size : q.count ≤ 128

def reference (q : Request) : List Byte :=
  (Libp2p.VarintPut.reference (UInt64.ofNat q.length)).map UInt8.toBitVec ++ q.bytes ++ [10]

def source (src : Word) (q : Request) := src + BitVec.ofNat 64 q.offset
def dest (dst : Word) (q : Request) := dst + BitVec.ofNat 64 (8 + q.width)
def displacement (i : Nat) := BitVec.ofNat 64 i

def fill {M : Type} (q : Request) (put : M → Word → Byte → M)
    (p : Word) (i : Nat) (m : M) : Nat → M
  | 0 => put m (p + displacement i) 10
  | n+1 => fill q put p (i+1) (put m (p + displacement i) (q.payload i)) n

def layout {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (dst : Word) (q : Request) (m : M) : M :=
  let first := put m (dst + 8) (BitVec.ofNat 8 q.length)
  let second := if q.short then first else put first (dst + 9) 1
  let head := store second dst (BitVec.ofNat 64 q.total)
  fill q put (dest dst q) 0 head q.count

/-- Store the EthLib lengthBytes and the framed size, then the original protocol ID followed by LF. -/
def referenceLayout {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (dst : Word) (q : Request) (m : M) : M :=
  let lengthBytes := (VarintPut.reference (UInt64.ofNat q.length)).map UInt8.toBitVec
  let first := put m (dst + 8) (lengthBytes[0]?.getD 0)
  let second := match lengthBytes[1]? with
    | none => first
    | some b => put first (dst + 9) b
  let head := store second dst (BitVec.ofNat 64 (reference q).length)
  fill q put (dst + BitVec.ofNat 64 (8 + lengthBytes.length)) 0 head q.count

def SameLayout (q r : Request) : Prop := q.offset = r.offset ∧ q.count = r.count

end Libp2p.MsProtoPut
