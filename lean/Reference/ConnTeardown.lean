import Reference.StreamKill
import Reference.PeerOther
import Reference.GossipPeerUp
import Reference.PeerDown
import Reference.ActionReserve
import Reference.HeapFree

namespace Libp2p.ConnTeardown

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

abbrev Byte := BitVec 8

structure Link where
  flags : Word
  ipLow : Word
  ipHigh : Word
  family : Word

/-- The records describe the stream list in removal order. The peer view and
    action count are those after draining it. The search sees the connection
    being removed with its peer field already cleared. -/
structure Request where
  connections : Nat
  index : Nat
  entries : List PeerOther.Entry
  streams : List StreamKill.Request
  peers : Nat
  peer : Word
  primary : Word
  peerFlags : Word
  replacement : Link
  flags : Word
  tag : Word
  reason : Word
  now : Word
  capacity : Nat
  offset : Nat
  used : Nat
  up : GossipPeerUp.Request
  down : PeerDown.Request
  rx : HeapFree.Request

def conn (q : Request) := q.connections + q.index * 1680
def peerOffset (q : Request) := q.peers + q.peer.toNat * 184
def alternate (q : Request) := PeerOther.reference q.peer (conn q) q.connections q.entries
def newIndex (q : Request) := (alternate q - q.connections) / 1680
def direction (q : Request) := (q.peerFlags &&& (~~~1)) ||| (q.replacement.flags &&& 1)
def reservation (q : Request) : ActionReserve.Request := ⟨q.capacity,q.offset,q.used,2,9⟩
def report (flags : Word) : Bool := flags &&& 1 != 0 && flags &&& 256 == 0

inductive Route where
  | quiet
  | failed
  | secondary
  | leave
  | takeover
  deriving DecidableEq, Repr

def select (peer flags primary : Word) (index other : Nat) : Route :=
  if peer = -1 then if report flags then .failed else .quiet
  else if primary ≠ word index then .secondary
  else if other = 0 then .leave else .takeover

def route (q : Request) := select q.peer q.flags q.primary q.index (alternate q)

def handoff {M : Type} (store : M → Word → Word → M) (p : Word)
    (index : Nat) (flags : Word) (link : Link) (m : M) :=
  let m := store (store m (p+8) (word index)) (p+72) flags
  let m := store (store m (p+96) link.ipLow) (p+104) link.ipHigh
  store m (p+112) link.family

def fill {M : Type} (store : M → Word → Word → M) (actions : Word)
    (r : ActionReserve.Request) (tag reason : Word) (m : M) :=
  let p := actions + word r.cursor
  store (store m (p+16) tag) (p+24) reason

def clear {M : Type} (store : M → Word → Word → M) (p : Word) (m : M) :=
  store (store (store (store m (p+128) 0) (p+136) 0) (p+152) 0) (p+1624) 0

structure Effects (M : Type) where
  store : M → Word → Word → M
  kill : StreamKill.Request → M → M
  up : GossipPeerUp.Request → M → M
  down : PeerDown.Request → M → M
  reserve : ActionReserve.Request → M → M
  free : HeapFree.Request → M → M

def drain {M : Type} (kill : StreamKill.Request → M → M) :
    List StreamKill.Request → M → M
  | [], m => m
  | r :: tail, m => drain kill tail (kill r m)

/-- Freeing the receive buffer and clearing parser state do not depend on
    whether a dial or disconnection notification fitted in the action list. -/
def reference {M : Type} (e : Effects M) (state actions : Word) (q : Request) (m : M) :=
  let p := state + word (conn q)
  let m := drain e.kill q.streams m
  let m := match route q with
    | .quiet => m
    | .failed =>
      let m := e.reserve (reservation q) (e.store m (p+8) (q.flags ||| 256))
      if ShellEvent.Fits (reservation q) then
        fill e.store actions (reservation q) q.tag q.reason m else m
    | .secondary => e.store m (p+16) (-1)
    | .leave => e.down q.down (e.store m (p+16) (-1))
    | .takeover =>
      e.up q.up (handoff e.store (state+word (peerOffset q)) (newIndex q) (direction q)
        q.replacement (e.store m (p+16) (-1)))
  (0#64, clear e.store p (e.free q.rx m))

end Libp2p.ConnTeardown
