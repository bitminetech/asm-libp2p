import Reference.Peer
import Reference.PeerOther
import Reference.ConnClose

namespace Libp2p.OnDisconnect

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Byte := BitVec 8

structure Round where
  entries : List PeerOther.Entry
  request : ConnClose.Request

structure Request where
  extent : Nat
  capacity : Nat
  handle : Word
  peers : Peer.Geometry
  headers : Nat → Word
  connections : Nat
  primary : Nat
  secondary : List Round
  last : Round

def lookup (q : Request) := Peer.lookup q.peers q.headers q.handle
def index (q : Request) := (q.handle <<< 32) >>> 32
def first (q : Request) := q.connections + q.primary * 1680
def other (q : Request) (r : Round) :=
  PeerOther.reference (index q) (first q) q.connections r.entries

/-- A stale handle has no effect. Drain the table in search order and
    issue the final close for the primary after the search is exhausted. -/
def reference {M : Type} (close : ConnClose.Request → M → M) (q : Request) (m : M) : Word × M :=
  (0, if lookup q = 0 then m else
    close q.last.request (q.secondary.foldl (fun u r => close r.request u) m))

end Libp2p.OnDisconnect
