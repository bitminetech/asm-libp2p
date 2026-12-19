import Reference.ConnTeardown
import Reference.Conn
import Reference.ConnFree

namespace Libp2p.OnDialFailed

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Byte := BitVec 8

structure Lookup where
  extent : Nat
  geometry : Conn.Geometry
  handle : Word
  header : Nat → Word
  flags : Word

def Lookup.result (v : Lookup) := Conn.lookup v.geometry v.header v.handle

structure Request where
  lookup : Lookup
  close : ConnTeardown.Request
  free : ConnFree.Request
  capacity : Nat

def offset (q : Request) := q.lookup.result
def phase (q : Request) := ((q.lookup.header (offset q) >>> 32).setWidth 32)
def masked (q : Request) := q.lookup.flags &&& 1024#64
def active (q : Request) := offset q ≠ 0 ∧ masked q = 0 ∧ phase q = 1

/-- Only TCP slots in the dialing or closing phase are released.
    A closing slot already completed teardown. -/
def reference {M : Type} (teardown : ConnTeardown.Request → M → M)
    (release : ConnFree.Request → M → M) (q : Request) (m : M) : Word × M :=
  (0, if offset q = 0 ∨ masked q ≠ 0 ∨ (phase q ≠ 7 ∧ phase q ≠ 1) then m else
      release q.free (if phase q = 7 then m else teardown q.close m))

end Libp2p.OnDialFailed
