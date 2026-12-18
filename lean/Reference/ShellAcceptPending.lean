import Reference.ShellAddress
import Reference.ShellAcceptOne

namespace Libp2p.ShellAcceptPending

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  extent : Nat
  offset : Nat
  count : Nat
  index : Nat
  listener : Word
  slots : Nat → Word
  errnoCell : Word

def Request.cursor (q : Request) := q.offset + q.count
def Request.room (q : Request) := q.extent - q.cursor

structure Valid (q : Request) : Prop where
  header : q.offset = 24
  whole : q.count % 8 = 0
  bounded : q.cursor ≤ q.extent
  limit : q.extent < 2^64
  slot : q.index < 4
  live : q.listener ≠ ShellAcceptOne.invalid

/-- Search the pending table in ascending order. A full table leaves
    the connection in the OS backlog. -/
def first (q : Request) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if q.slots i = ShellAcceptOne.invalid then some i else first q (i+1) n

def reserve (q : Request) : Option Nat :=
  if q.room < 56 then none else first q 0 16

structure Reply where
  result : Word
  peer : ShellAddress.NativeValue

def failed (r : Reply) : Prop := 2^63 ≤ r.result.toNat
instance (r : Reply) : Decidable (failed r) := inferInstanceAs (Decidable (2^63 ≤ r.result.toNat))

structure Accepted where
  slot : Nat
  token : Word
  address : ShellSockaddr.AddressValue

def address (os : ShellSockaddr.Layout) (r : Reply) :=
  (ShellAddress.reference os r.peer).getD ⟨0,0,0,0⟩

def reference (os : ShellSockaddr.Layout) (q : Request) (r : Reply) : Option Accepted :=
  (reserve q).bind fun i => if failed r then none else some ⟨i,r.result,address os r⟩

def record (a : Accepted) : List Word :=
  [56,1,a.token,a.address.family,a.address.port,a.address.lowIP,a.address.highIP]

def newCount (q : Request) (a : Option Accepted) := q.count + (if a.isSome then 56 else 0)

def slotValue (q : Request) (a : Option Accepted) (j : Nat) :=
  match a with
  | some r => if r.slot = j then r.token else q.slots j
  | none => q.slots j

end Libp2p.ShellAcceptPending
