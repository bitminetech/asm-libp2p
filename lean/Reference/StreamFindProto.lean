import EthLib.Base.Bytes

namespace Libp2p.StreamFindProto

abbrev Word := BitVec 64
abbrev Bytes := List (BitVec 8)
def sentinel : Word := -1#64

structure Entry where
  data : ByteArray
  length : Nat
  fits : length ≤ data.size

structure Request where
  extent : Nat
  table : Nat
  entries : List Entry
  buffer : ByteArray
  skip : Nat
  count : Nat
  fits : skip + count + 1 ≤ buffer.size

def Entry.name (e : Entry) : Bytes :=
  (EthLib.Base.readBytes e.data 0 e.length (by simpa using e.fits)).toList.map UInt8.toBitVec

/-- The caller has accepted a complete negotiation message. Only bytes between
the varint prefix and the final newline belong to the proposed protocol ID. -/
def name (q : Request) : Bytes :=
  (EthLib.Base.readBytes q.buffer q.skip q.count (by have := q.fits; omega)).toList.map UInt8.toBitVec

def lookup (q : Request) (i : Nat) : List Entry → Word
  | [] => sentinel
  | e :: rest => if e.name = name q then BitVec.ofNat 64 i else lookup q (i+1) rest

def reference (q : Request) : Word := lookup q 0 q.entries

structure Valid (q : Request) : Prop where
  header : 2008 ≤ q.extent
  aligned : q.table % 8 = 0
  extent : q.extent < 2^64
  table : q.table + q.entries.length * 136 ≤ q.extent
  limit : q.entries.length ≤ 64
  payload : q.buffer.size = 136
  rows : ∀ e ∈ q.entries, e.data.size = 128 ∧ 1 ≤ e.length

def record (state : Word) (q : Request) (i : Nat) : Word :=
  state + BitVec.ofNat 64 (q.table + i * 136)
def proposal (query : Word) (q : Request) := query + BitVec.ofNat 64 q.skip + 16#64

def Stored (byte : Word → BitVec 8) (p : Word) : Bytes → Prop
  | [] => True
  | b :: bs => byte p = b ∧ Stored byte (p + 1#64) bs

def TableAt (read : Word → Word) (byte : Word → BitVec 8) (p : Word) : List Entry → Prop
  | [] => True
  | e :: tail => read p = BitVec.ofNat 64 e.length ∧
      Stored byte (p + 8#64) e.name ∧ TableAt read byte (p + 136#64) tail

def DataAt (read : Word → Word) (byte : Word → BitVec 8) (state query : Word) (q : Request) : Prop :=
  read (state + 1448#64) = BitVec.ofNat 64 q.table ∧
  read (state + 1456#64) = BitVec.ofNat 64 q.entries.length ∧
  read query = BitVec.ofNat 64 (q.skip + q.count + 1) ∧
  read (query + 8#64) = BitVec.ofNat 64 q.skip ∧
  Stored byte (proposal query q) (name q) ∧ TableAt read byte (record state q 0) q.entries

def SameLayout (q r : Request) : Prop :=
  q.table = r.table ∧ q.skip = r.skip ∧ name q = name r ∧
    q.entries.map Entry.name = r.entries.map Entry.name

def Outcome (q : Request) : Prop :=
  reference q = ((q.entries.map Entry.name).findIdx? (· == name q) |>.map
    (BitVec.ofNat 64)).getD sentinel

def comparePath {α : Type} (probe : List α) (pair : Word → Word → List α)
    (next : List α) (l r : Word) : Bytes → Bytes → List α
  | b :: bs, c :: cs => probe ++ pair l r ++
      (if b = c then next ++ comparePath probe pair next (l+1) (r+1) bs cs else [])
  | _, _ => probe

def scan {α : Type} (needle : Bytes) (data : Word) (empty : List α) (test : Word → List α)
    (beginBytes probe : List α) (pair : Word → Word → List α) (next advance : List α)
    (p : Word) : List Bytes → List α
  | [] => empty
  | e :: tail => test p ++
      (if e.length = needle.length then beginBytes ++ comparePath probe pair next data (p+8) needle e else []) ++
      (if e = needle then [] else advance ++
        scan needle data empty test beginBytes probe pair next advance (p+136) tail)

end Libp2p.StreamFindProto
