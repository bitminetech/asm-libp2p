import EthLib.Base.Bytes
import Reference.DwRing

namespace Libp2p.Dontwant

abbrev Word := BitVec 64
abbrev Bytes := List (BitVec 8)


structure Entry where
  stamp : Word
  data : ByteArray
  length : Nat
  fits : length ≤ data.size

structure Request where
  extent : Nat
  start : Nat
  peers : Nat
  peer : Nat
  now : Word
  ttl : Word
  entries : List Entry
  buffer : ByteArray
  count : Nat
  fits : count ≤ buffer.size

def Entry.name (e : Entry) : Bytes :=
  (EthLib.Base.readBytes e.data 0 e.length (by simpa using e.fits)).toList.map UInt8.toBitVec

def payload (q : Request) : List UInt8 :=
  (EthLib.Base.readBytes q.buffer 0 q.count (by simpa using q.fits)).toList

def name (q : Request) : Bytes := (payload q).map UInt8.toBitVec

def live (q : Request) (e : Entry) : Prop := q.now - e.stamp < q.ttl

instance (q : Request) (e : Entry) : Decidable (live q e) := by unfold live; infer_instance

def matchesID (q : Request) (e : Entry) : Prop := live q e ∧ e.name = name q

instance (q : Request) (e : Entry) : Decidable (matchesID q e) := by unfold matchesID; infer_instance

def lookup (q : Request) : List Entry → Word
  | [] => 0
  | e :: rest => if matchesID q e then 1 else lookup q rest

def reference (q : Request) : Word := lookup q q.entries

def ring (q : Request) := DwRing.ringOffset q.start q.entries.length q.peer
def record (state : Word) (q : Request) (i : Nat) : Word :=
  state + BitVec.ofNat 64 (ring q + i * 48)
def proposal (query : Word) (_q : Request) := query

structure Valid (q : Request) : Prop where
  layout : DwRing.Layout q.extent q.start q.peers q.entries.length
  peer : q.peer < q.peers
  extent : q.extent < 2^64
  payload : q.buffer.size = 32
  nonempty : 0 < q.count
  rows : ∀ e ∈ q.entries, e.data.size = 32

def Stored (byte : Word → BitVec 8) (p : Word) : Bytes → Prop
  | [] => True
  | b :: bs => byte p = b ∧ Stored byte (p + 1#64) bs

def TableAt (read : Word → Word) (byte : Word → BitVec 8)
    (state : Word) (q : Request) (i : Nat) : List Entry → Prop
  | [] => True
  | e :: tail =>
      read (record state q i + 8) = BitVec.ofNat 64 e.length ∧
      read (record state q i) = e.stamp ∧
      Stored byte (record state q i + 16) e.name ∧
      TableAt read byte state q (i+1) tail

def DataAt (read : Word → Word) (byte : Word → BitVec 8)
    (state query out : Word) (q : Request) :=
  read (state+1176) = BitVec.ofNat 64 q.entries.length ∧
  read (state+1480) = BitVec.ofNat 64 q.start ∧ read (state+1568) = q.now ∧
  read (state+1184) = q.ttl ∧ read out = BitVec.ofNat 64 q.peer ∧
  read (out+8) = BitVec.ofNat 64 q.count ∧ Stored byte query (name q) ∧
  TableAt read byte state q 0 q.entries

/-- Ring contents, message IDs, heartbeat and TTL are public inputs. -/
def SameLayout (q r : Request) : Prop :=
  q.start = r.start ∧ q.entries = r.entries ∧ q.peer = r.peer ∧
  q.now = r.now ∧ q.ttl = r.ttl ∧ q.count = r.count ∧ name q = name r

def Outcome (q : Request) : Prop :=
  reference q = if q.entries.any (fun e => decide (matchesID q e)) then 1 else 0

def comparePath {α : Type} (probe : List α) (pair : Word → Word → List α)
    (next : List α) (l r : Word) : Bytes → Bytes → List α
  | b :: bs, c :: cs => probe ++ pair l r ++
      (if b = c then next ++ comparePath probe pair next (l+1) (r+1) bs cs else [])
  | _, _ => probe

def scan {α : Type} (q : Request) (data : Word) (empty : List α)
    (test age : Nat → List α) (beginBytes probe : List α) (pair : Word → Word → List α)
    (next advance hit : List α) (atRow : Nat → Word) (i : Nat) : List Entry → List α
  | [] => empty
  | e :: tail => test i ++
      (if e.length = q.count then age i ++
        (if live q e then beginBytes ++ comparePath probe pair next data (atRow i + 16) (name q) e.name
         else []) else []) ++
      (if matchesID q e then hit else advance ++
        scan q data empty test age beginBytes probe pair next advance hit atRow (i+1) tail)

end Libp2p.Dontwant
