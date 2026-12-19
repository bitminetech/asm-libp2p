import Reference.ConnTeardown
import Reference.QConnOf
import Reference.ConnFree

namespace Libp2p.QClosed

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Byte := BitVec 8

structure Request where
  lookup : QConnOf.Lookup
  close : ConnTeardown.Request
  free : ConnFree.Request
  capacity : Nat

def offset (q : Request) := q.lookup.result
def phase (q : Request) := q.lookup.phase q.lookup.index
def active (q : Request) := offset q ≠ 0 ∧ phase q ≠ 7

/-- A stale handle is ignored. Only a transition into closing needs
    teardown. Both live and previously closing slots are released. -/
def reference {M : Type} (teardown : ConnTeardown.Request → M → M)
    (release : ConnFree.Request → M → M) (q : Request) (m : M) : Word × M :=
  (0, if offset q = 0 then m else
      release q.free (if phase q = 7 then m else teardown q.close m))

end Libp2p.QClosed
