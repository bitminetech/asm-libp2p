namespace Libp2p.ShellConnEvent

structure Request where
  extent : Nat
  offset : Nat
  count : Nat
  kind : BitVec 64
  handle : BitVec 64
  value : BitVec 64

def Request.cursor (q : Request) := q.offset + q.count
def Request.length (_ : Request) : Nat := 32
def Request.room (q : Request) := q.extent - q.cursor
def Fits (q : Request) : Prop := q.length ≤ q.room
instance (q : Request) : Decidable (Fits q) := inferInstanceAs (Decidable (q.length ≤ q.room))

structure Valid (q : Request) : Prop where
  header : 24 ≤ q.offset
  aligned : q.offset % 8 = 0
  whole : q.count % 8 = 0
  within : q.cursor ≤ q.extent
  sizeFits : q.extent < 2^64

def status (q : Request) : BitVec 64 := if Fits q then 0 else 1

/-- Header and body of the newly reserved record, in little-endian u64 fields. -/
def record (q : Request) (i : Nat) : BitVec 64 :=
  match i with
  | 0 => BitVec.ofNat 64 q.length
  | 1 => q.kind
  | 2 => q.handle
  | 3 => q.value
  | _ => 0

def newCount (q : Request) : Nat := if Fits q then q.count + q.length else q.count

abbrev U64 := BitVec 64

def dest (state : U64) (q : Request) := state + BitVec.ofNat 64 q.cursor

inductive Target (state : U64) (q : Request) : U64 → Prop
  | count : Target state q (state + 16)
  | size : Target state q (dest state q)
  | kind : Target state q (dest state q + 8)
  | handle : Target state q (dest state q + 16)
  | value : Target state q (dest state q + 24)

def appendRecord {M : Type} (put : M → U64 → U64 → M) (state : U64) (q : Request) (m : M) : M :=
  if Fits q then
    let p := dest state q
    let count := put m (state + 16) (BitVec.ofNat 64 (newCount q))
    let size := put count p (record q 0)
    let tag := put size (p + 8) (record q 1)
    let handle := put tag (p + 16) (record q 2)
    put handle (p + 24) (record q 3)
  else m

def SameLayout (q r : Request) : Prop :=
  q.extent = r.extent ∧ q.offset = r.offset ∧ q.count = r.count

end Libp2p.ShellConnEvent
