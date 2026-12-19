import Reference.ConnTeardown
import Reference.Conn
import Reference.ConnFree
import Reference.QReason

namespace Libp2p.QDialFailed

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
  raw : Word
  close : ConnTeardown.Request
  free : ConnFree.Request
  capacity : Nat

def offset (q : Request) := q.lookup.result
def phase (q : Request) := ((q.lookup.header (offset q) >>> 32).setWidth 32)
def masked (q : Request) := q.lookup.flags &&& 1024#64
def active (q : Request) := offset q ≠ 0 ∧ masked q ≠ 0 ∧ phase q = 1

/-- Only a dialing QUIC slot is released. The failure code is translated
    before teardown so the dial notification uses the public reason. -/
def reference {M : Type} (teardown : ConnTeardown.Request → M → M)
    (release : ConnFree.Request → M → M) (q : Request) (m : M) : Word × M :=
  (0, if offset q = 0 ∨ masked q = 0 ∨ phase q ≠ 1 then m else
      release q.free (teardown { q.close with reason := QReason.translate q.raw } m))

end Libp2p.QDialFailed
