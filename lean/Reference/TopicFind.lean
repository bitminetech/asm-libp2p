import EthLib.Base.Bytes
import Reference.Hash

namespace Libp2p.TopicFind

abbrev Word := BitVec 64
abbrev Bytes := List (BitVec 8)
def sentinel : Word := -1#64

structure Entry where
  used : Bool
  hash : Word
  data : ByteArray
  raw : Nat
  fits : raw ≤ data.size

structure Request where
  extent : Nat
  table : Nat
  entries : List Entry
  buffer : ByteArray
  raw : Nat
  fits : raw ≤ buffer.size

def tag (w : Word) : Bytes :=
  (List.range 8).map fun i => (w >>> (8*i)).setWidth 8

def Entry.length (e : Entry) := if e.used then e.raw + 8 else 0
def Request.count (q : Request) := q.raw + 8

def Entry.name (e : Entry) : Bytes :=
  if e.used then tag e.hash ++
    (EthLib.Base.readBytes e.data 0 e.raw (by simpa using e.fits)).toList.map UInt8.toBitVec
  else []

/-- Compare the little-endian cache tag and the entire topic name, including embedded zeros. -/
def name (q : Request) : Bytes :=
  let bytes := (EthLib.Base.readBytes q.buffer 0 q.raw (by simpa using q.fits)).toList
  tag (Hash.digest bytes) ++ bytes.map UInt8.toBitVec

def lookup (q : Request) (i : Nat) : List Entry → Word
  | [] => sentinel
  | e :: rest => if e.name = name q then BitVec.ofNat 64 i else lookup q (i+1) rest

def reference (q : Request) : Word := lookup q 0 q.entries

structure Valid (q : Request) : Prop where
  header : 2008 ≤ q.extent
  aligned : q.table % 8 = 0
  extent : q.extent < 2^64
  table : q.table + q.entries.length * 456 ≤ q.extent
  limit : q.entries.length ≤ 4096
  payload : q.buffer.size = 256
  rows : ∀ e ∈ q.entries, e.data.size = 256

def record (state : Word) (q : Request) (i : Nat) : Word :=
  state + BitVec.ofNat 64 (q.table + i * 456)
def proposal (query : Word) (_q : Request) := query + 8#64

def Stored (byte : Word → BitVec 8) (p : Word) : Bytes → Prop
  | [] => True
  | b :: bs => byte p = b ∧ Stored byte (p + 1#64) bs

def TableAt (read : Word → Word) (byte : Word → BitVec 8) (p : Word) : List Entry → Prop
  | [] => True
  | e :: tail => read (p+16#64) = BitVec.ofNat 64 e.raw ∧ read p = (if e.used then 1#64 else 0#64) ∧
      Stored byte (p + 24#64) e.name ∧ TableAt read byte (p + 456#64) tail

def DataAt (read : Word → Word) (byte : Word → BitVec 8) (state query : Word) (q : Request) : Prop :=
  read (state + 1344#64) = BitVec.ofNat 64 q.table ∧
  read (state + 1352#64) = BitVec.ofNat 64 q.entries.length ∧
  read query = BitVec.ofNat 64 q.raw ∧
  Stored byte (proposal query q) (name q) ∧ TableAt read byte (record state q 0) q.entries

def SameLayout (q r : Request) : Prop :=
  q.table = r.table ∧ name q = name r ∧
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
      (if e.length = needle.length then beginBytes ++ comparePath probe pair next data (p+24) needle e else []) ++
      (if e = needle then [] else advance ++
        scan needle data empty test beginBytes probe pair next advance (p+456) tail)

end Libp2p.TopicFind
