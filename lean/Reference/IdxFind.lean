import EthLib.Base.Bytes
import Reference.Hash

namespace Libp2p.IdxFind

abbrev Word := BitVec 64
abbrev Bytes := List (BitVec 8)
def sentinel : Word := -1#64

structure Entry where
  index : Nat
  data : ByteArray
  length : Nat
  fits : length ≤ data.size

structure Request where
  extent : Nat
  index : Nat
  slots : Nat
  table : Nat
  stride : Nat
  entries : List Entry
  buffer : ByteArray
  count : Nat
  fits : count ≤ buffer.size

def Entry.name (e : Entry) : Bytes :=
  (EthLib.Base.readBytes e.data 0 e.length (by simpa using e.fits)).toList.map UInt8.toBitVec

def payload (q : Request) : List UInt8 :=
  (EthLib.Base.readBytes q.buffer 0 q.count (by simpa using q.fits)).toList

def name (q : Request) : Bytes := (payload q).map UInt8.toBitVec

def home (q : Request) : Nat := (Hash.digest (payload q)).toNat % q.slots
def pos (q : Request) (i : Nat) : Nat := (home q + i) % q.slots
def row (q : Request) (i : Nat) : Nat := (q.entries[i]?.map Entry.index).getD 0

/-- The occupied prefix starts at the FNV-1a home and ends before the first vacant cell. -/
def lookup (q : Request) : List Entry → Word
  | [] => sentinel
  | e :: rest => if e.name = name q then BitVec.ofNat 64 e.index else lookup q rest

def reference (q : Request) : Word := lookup q q.entries

structure Valid (q : Request) : Prop where
  aligned : q.table % 8 = 0
  alignedIndex : q.index % 8 = 0
  alignedStride : q.stride % 8 = 0
  stride : 40 ≤ q.stride
  extent : q.extent < 2^64
  index : q.index + q.slots * 4 ≤ q.extent
  table : q.table + q.slots / 2 * q.stride ≤ q.extent
  slots : q.slots ≤ 33554432
  limit : q.entries.length < q.slots
  payload : q.buffer.size = 32
  rows : ∀ e ∈ q.entries, e.data.size = 32 ∧ e.index < q.slots / 2

def record (state : Word) (q : Request) (i : Nat) : Word :=
  state + BitVec.ofNat 64 (q.table + row q i * q.stride)
def cell (state : Word) (q : Request) (i : Nat) : Word :=
  state + BitVec.ofNat 64 (q.index + pos q i * 4)
def proposal (query : Word) (_q : Request) := query + 48#64

def Stored (byte : Word → BitVec 8) (p : Word) : Bytes → Prop
  | [] => True
  | b :: bs => byte p = b ∧ Stored byte (p + 1#64) bs

def TableAt (read : Word → Word) (read32 : Word → BitVec 32) (byte : Word → BitVec 8)
    (state : Word) (q : Request) (i : Nat) : List Entry → Prop
  | [] => read32 (cell state q i) = 0
  | e :: tail =>
      read32 (cell state q i) = BitVec.ofNat 32 (e.index+1) ∧
      read (record state q i) = BitVec.ofNat 64 e.length ∧
      Stored byte (record state q i + 8) e.name ∧
      TableAt read read32 byte state q (i+1) tail

def DataAt (read : Word → Word) (read32 : Word → BitVec 32) (byte : Word → BitVec 8)
    (state query : Word) (q : Request) : Prop :=
  read query = BitVec.ofNat 64 q.index ∧
  read (query + 8) = BitVec.ofNat 64 q.slots ∧
  read (query + 16) = BitVec.ofNat 64 q.table ∧
  read (query + 24) = BitVec.ofNat 64 q.stride ∧
  read (query + 32) = BitVec.ofNat 64 (home q) ∧
  read (query + 40) = BitVec.ofNat 64 q.count ∧
  Stored byte (proposal query q) (name q) ∧ TableAt read read32 byte state q 0 q.entries

def SameLayout (q r : Request) : Prop :=
  q.index = r.index ∧ q.slots = r.slots ∧ q.table = r.table ∧ q.stride = r.stride ∧
  payload q = payload r ∧ q.entries.map Entry.index = r.entries.map Entry.index ∧
  q.entries.map Entry.name = r.entries.map Entry.name

def Outcome (q : Request) : Prop :=
  reference q = ((q.entries.find? (fun e => e.name == name q)).map
    (fun e => BitVec.ofNat 64 e.index)).getD sentinel

def comparePath {α : Type} (probe : List α) (pair : Word → Word → List α)
    (next : List α) (l r : Word) : Bytes → Bytes → List α
  | b :: bs, c :: cs => probe ++ pair l r ++
      (if b = c then next ++ comparePath probe pair next (l+1) (r+1) bs cs else [])
  | _, _ => probe

def scan {α : Type} (needle : Bytes) (data : Word) (empty : List α) (test : Nat → List α)
    (beginBytes probe : List α) (pair : Word → Word → List α) (next advance : List α)
    (atRow : Nat → Word) (i : Nat) : List Bytes → List α
  | [] => empty
  | e :: tail => test i ++
      (if e.length = needle.length then beginBytes ++ comparePath probe pair next data (atRow i + 8) needle e else []) ++
      (if e = needle then [] else advance ++
        scan needle data empty test beginBytes probe pair next advance atRow (i+1) tail)

end Libp2p.IdxFind
