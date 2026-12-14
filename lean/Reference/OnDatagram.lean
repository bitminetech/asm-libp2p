namespace Libp2p.OnDatagram

structure Request where
  extent : Nat
  offset : Nat
  count : Nat
  words : Nat
  payload : Nat → BitVec 64

def Request.kind (_ : Request) : BitVec 64 := 1

def Request.cursor (q : Request) := q.offset + q.count
def Request.length (q : Request) := 16 + q.words * 8
def Request.room (q : Request) := q.extent - q.cursor
def Fits (q : Request) : Prop := q.length ≤ q.room
instance (q : Request) : Decidable (Fits q) := inferInstanceAs (Decidable (q.length ≤ q.room))

structure Valid (q : Request) : Prop where
  header : 24 ≤ q.offset
  aligned : q.offset % 8 = 0
  whole : q.count % 8 = 0
  within : q.cursor ≤ q.extent
  sizeFits : q.extent < 2^64
  lengthFits : q.length < 2^64

def status (q : Request) : BitVec 64 := if Fits q then 0 else 1

/-- Header and body of the incoming datagram, in little-endian u64 fields. -/
def record (q : Request) (i : Nat) : BitVec 64 :=
  match i with
  | 0 => BitVec.ofNat 64 q.length
  | 1 => q.kind
  | i => q.payload (i - 2)

def newCount (q : Request) : Nat := if Fits q then q.count + q.length else q.count

def reference (q : Request) (before : Nat → BitVec 64) (offset : Nat) : BitVec 64 :=
  if Fits q then
    if offset = 16 then BitVec.ofNat 64 (newCount q)
    else if q.cursor ≤ offset ∧ offset < q.cursor + q.length then record q ((offset - q.cursor) / 8)
    else before offset
  else before offset

abbrev U64 := BitVec 64

def dest (state : U64) (q : Request) := state + BitVec.ofNat 64 q.cursor
def displacement (i : Nat) := BitVec.ofNat 64 (16 + i * 8)

inductive Target (state : U64) (q : Request) : U64 → Prop
  | count : Target state q (state + 16)
  | size : Target state q (dest state q)
  | kind : Target state q (dest state q + 8)
  | body (i : Nat) (inside : i < q.words) : Target state q (dest state q + displacement i)

def fill {M : Type} (q : Request) (put : M → U64 → U64 → M) (p : U64) (i : Nat) (m : M) : Nat → M
  | 0 => m
  | n+1 => fill q put p (i+1) (put m (p + displacement i) (q.payload i)) n

def appendRecord {M : Type} (put : M → U64 → U64 → M) (state : U64) (q : Request) (m : M) : M :=
  if Fits q then
    let p := dest state q
    let count := put m (state + 16) (BitVec.ofNat 64 (newCount q))
    let size := put count p (record q 0)
    fill q put p 0 (put size (p + 8) (record q 1)) q.words
  else m

def SameLayout (q r : Request) : Prop :=
  q.extent = r.extent ∧ q.offset = r.offset ∧ q.count = r.count ∧ q.words = r.words

end Libp2p.OnDatagram
