import Reference.StreamOpen
import Reference.DwRing
import Reference.Zero

namespace Libp2p.GossipPeerUp

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

structure Request where
  stream : StreamOpen.Request
  peers : Nat
  capacity : Nat
  rings : Nat
  width : Nat
  index : Nat

def peer (q : Request) := word (q.peers + q.index * 184)
def ring (q : Request) := word (DwRing.ringOffset q.rings q.width q.index)
def bytes (q : Request) := q.width * DwRing.recordSize
def job (q : Request) : Zero.Job := ⟨bytes q, 0, bytes q⟩
def conn (q : Request) := StreamOpen.conn q.stream
def count (q : Request) := q.stream.offer.v12 + q.stream.offer.v13 + 1
def opened (q : Request) := StreamOpen.opened q.stream
def indexOf (q : Request) :=
  word (StreamIndex.slotIndex q.stream.table.streams.offset (opened q).toNat)

def reset {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  store (store m (p+peer q+168) 0) (p+peer q+176) 0

/-- The zero and opening operations own disjoint ring and stream storage.
Only a successful opening publishes an index, which may itself be zero. -/
def reference {M : Type} (store : M → Word → Word → M)
    (clear : M → Word → Nat → M) (attempt : M → StreamOpen.Request → M)
    (p : Word) (q : Request) (m : M) :=
  let m := clear (reset store p q m) (p+ring q) (bytes q)
  let m := attempt m q.stream
  if opened q = 0 then m else store m (p+peer q+80) (indexOf q)

end Libp2p.GossipPeerUp
