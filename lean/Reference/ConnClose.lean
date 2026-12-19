import Reference.ConnTeardown
import Reference.ConnHandle
import Reference.ConnSendClose
import Reference.QReason

namespace Libp2p.ConnClose

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Byte := BitVec 8

structure Request where
  extent : Nat
  pick : ConnHandle.Selection extent
  header : Word
  close : ConnTeardown.Request
  send : ConnSendClose.Request
  capacity : Nat

def offset (q : Request) := Slot.recordOffset q.pick.table q.pick.index
def phase (q : Request) := q.header >>> 32
def active (q : Request) := 1 ≤ (phase q).toNat ∧ (phase q).toNat < 7
instance (q : Request) : Decidable (active q) := by unfold active; infer_instance

def closingWord (header : Word) := ((header <<< 32) >>> 32) + (7#64 <<< 32)

/-- A live slot is drained, marked closing and passed to the transport close
    sender. The slot stays allocated until the transport acknowledges closure. -/
def reference {M : Type} (teardown : ConnTeardown.Request → M → M)
    (mark : Word → M → M) (send : ConnSendClose.Request → M → M) (q : Request) (m : M) : Word × M :=
  (0, if active q then send q.send (mark (closingWord q.header) (teardown q.close m)) else m)

end Libp2p.ConnClose
