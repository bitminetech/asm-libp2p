import EthLib.Base.Bytes

namespace Libp2p.StreamIsProposal

abbrev Word := BitVec 64
abbrev Bytes := List (BitVec 8)

structure Entry where
  data : ByteArray
  length : Nat
  fits : length ≤ data.size

structure Request where
  entry : Entry
  buffer : ByteArray
  skip : Nat
  count : Nat
  fits : skip + count + 1 ≤ buffer.size

def Request.extent (q : Request) := 8 + q.entry.data.size

def Entry.name (e : Entry) : Bytes :=
  (EthLib.Base.readBytes e.data 0 e.length (by simpa using e.fits)).toList.map UInt8.toBitVec

/-- The caller has accepted a complete negotiation message. Only bytes between
the varint prefix and the final newline belong to the proposed protocol ID. -/
def name (q : Request) : Bytes :=
  (EthLib.Base.readBytes q.buffer q.skip q.count (by have := q.fits; omega)).toList.map UInt8.toBitVec

def reference (q : Request) : Word :=
  if q.entry.name = name q then 1 else 0

structure Valid (q : Request) : Prop where
  payload : q.buffer.size = 136
  capacity : q.entry.data.size = 16 ∨ q.entry.data.size = 128
  nonempty : 1 ≤ q.entry.length

def proposal (query : Word) (q : Request) := query + BitVec.ofNat 64 q.skip + 16#64

def Stored (byte : Word → BitVec 8) (p : Word) : Bytes → Prop
  | [] => True
  | b :: bs => byte p = b ∧ Stored byte (p + 1#64) bs

def DataAt (read : Word → Word) (byte : Word → BitVec 8) (state query : Word) (q : Request) : Prop :=
  read state = BitVec.ofNat 64 q.entry.length ∧
  read query = BitVec.ofNat 64 (q.skip + q.count + 1) ∧
  read (query + 8#64) = BitVec.ofNat 64 q.skip ∧
  Stored byte (proposal query q) (name q) ∧ Stored byte (state + 8#64) q.entry.name

def SameLayout (q r : Request) : Prop :=
  q.skip = r.skip ∧ name q = name r ∧ q.entry.name = r.entry.name

def Outcome (q : Request) : Prop :=
  (reference q = 1 ↔ q.entry.length = q.count ∧ q.entry.name = name q) ∧
  (reference q = 0 ↔ q.entry.name ≠ name q)

def comparePath {α : Type} (probe : List α) (pair : Word → Word → List α)
    (next : List α) (l r : Word) : Bytes → Bytes → List α
  | b :: bs, c :: cs => probe ++ pair l r ++
      (if b = c then next ++ comparePath probe pair next (l+1) (r+1) bs cs else [])
  | _, _ => probe

end Libp2p.StreamIsProposal
