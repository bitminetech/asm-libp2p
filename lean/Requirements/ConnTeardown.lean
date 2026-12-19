import Reference.ConnTeardown
import Requirements.StreamKill
import Requirements.GossipPeerUp
import Requirements.PeerDown

namespace Libp2p.ConnTeardown

structure Args where
  state : Word
  input : Word
  actions : Word
  now : Word
  q : Request

def covers (p : Word) (size : Nat) (x : Word) := ∃ i, i < size ∧ x = p + word i
def disjoint (p : Word) (size : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p size x → ¬covers r n x
def Args.extent (a : Args) := a.q.rx.extent
def Args.buffers (a : Args) : List (Word × Nat) :=
  [(a.state,a.extent),(a.input,16),(a.actions,a.q.capacity),(a.now,8)]
def Args.data (a : Args) (x : Word) := ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x
def Args.writes (a : Args) (x : Word) :=
  covers a.state a.extent x ∨ covers a.actions a.q.capacity x
def Args.connection (a : Args) := a.state + word (conn a.q)
def Args.peer (a : Args) := a.state + word (peerOffset a.q)
def Args.other (a : Args) := a.state + word (alternate a.q)
def Args.record (a : Args) := a.actions + word (reservation a.q).cursor
def Args.stream (a : Args) (r : StreamKill.Request) := a.state + StreamKill.slot r
def Args.row (a : Args) (r : StreamKill.Request) := a.state + word (StreamFree.gossip r.free)
def Args.departure (a : Args) (request : Word) : PeerDown.Args :=
  ⟨a.state,request,a.actions,a.q.down⟩

def head : List StreamKill.Request → Word
  | [] => -1
  | r :: _ => StreamFree.index r.free

def paid (r : StreamKill.Request) : Nat :=
  match StreamKill.delivery r with
  | .reset => 24
  | .failed => 32
  | .silent => 0

structure Member (q : Request) (r : StreamKill.Request) : Prop where
  valid : StreamKill.Valid r
  connections : r.free.connections = q.connections
  owner : r.free.owner = q.index
  peers : r.free.peers = q.peers
  extent : r.free.extent = q.rx.extent
  first : r.free.prev = -1
  capacity : r.failure.extent = q.capacity
  offset : r.failure.offset = q.offset
  closed : r.failure.reason = 7

def Chain (q : Request) : List StreamKill.Request → Nat → Prop
  | [], used => q.used = used
  | r :: tail, used =>
    Member q r ∧ r.free.next = head tail ∧ r.free.live = word (tail.length+1) ∧
    r.failure.count = used ∧ Chain q tail (used + paid r)

def primary (q : Request) := q.peer ≠ -1 ∧ q.primary = word q.index

structure Geometry (a : Args) : Prop where
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2
  layout : PeerOther.Geometry a.state.toNat a.extent a.q.connections a.q.entries.length
  within : a.q.index < a.q.entries.length
  peerLayout : a.q.peer ≠ -1 → a.q.peers % 8 = 0 ∧
    a.q.connections + 1680*a.q.entries.length ≤ a.q.peers ∧
    peerOffset a.q + 184 ≤ a.q.rx.start ∧ a.q.primary.toNat < a.q.entries.length
  streams : a.q.streams.length ≤ 256
  unique : (a.q.streams.map fun r => StreamFree.index r.free).Nodup
  chain : ∃ used, Chain a.q a.q.streams used
  action : ShellEvent.Valid (reservation a.q)
  rx : HeapFree.Valid a.q.rx
  up : primary a.q → alternate a.q ≠ 0 → GossipPeerUp.Valid a.q.up ∧
    a.q.up.index = a.q.peer.toNat ∧ a.q.up.peers = a.q.peers ∧
    a.q.up.stream.table.owner = newIndex a.q ∧ a.q.up.stream.table.connections = a.q.connections ∧
    a.q.up.extent = a.extent
  down : primary a.q → alternate a.q = 0 →
    a.q.down.departure.peer = a.q.peer ∧ a.q.down.departure.now = a.q.now ∧
    a.q.down.departure.extent = a.extent ∧ a.q.down.peerOffset = peerOffset a.q ∧
    a.q.down.extent = a.q.capacity ∧ a.q.down.written = a.q.used ∧ a.q.offset = 24

structure Inputs (a : Args) (read : Word → Word) : Prop where
  reason : read a.input = a.q.reason
  offset : read (a.input+8) = word (conn a.q)
  now : read a.now = a.q.now
  streams : read (a.connection+1520) = head a.q.streams
  live : read (a.connection+1528) = word a.q.streams.length
  peer : read (a.connection+16) = a.q.peer
  table : read (a.state+1296) = word a.q.connections
  count : read (a.state+1304) = word a.q.entries.length
  peers : read (a.state+1328) = word a.q.peers
  rx : read (a.connection+128) = a.q.rx.offset
  flags : read (a.connection+8) = a.q.flags
  tag : read (a.connection+24) = a.q.tag
  actions : read a.actions = word a.q.capacity
  start : read (a.actions+8) = word a.q.offset
  written : ∃ used, Chain a.q a.q.streams used ∧ read (a.actions+16) = word used

inductive Args.editWord (a : Args) : Word → Prop
  | connField (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 1680) :
      a.editWord (a.connection + word off)
  | peerField (bound : a.q.peer ≠ -1) (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 184) :
      a.editWord (a.peer + word off)
  | actionField (fits : ShellEvent.Fits (reservation a.q)) (off : Nat)
      (body : off = 16 ∨ off = 24) : a.editWord (a.record + word off)

inductive Args.readWord (a : Args) : Word → Prop
  | input : a.readWord a.input
  | offset : a.readWord (a.input+8)
  | now : a.readWord a.now
  | config (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 2008) :
      a.readWord (a.state + word off)
  | connField (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 1680) :
      a.readWord (a.connection + word off)
  | peerField (bound : a.q.peer ≠ -1) (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 184) :
      a.readWord (a.peer + word off)
  | alternateField (hit : alternate a.q ≠ 0) (off : Nat) (aligned : off % 8 = 0)
      (fits : off+8 ≤ 1680) : a.readWord (a.other + word off)
  | streamField (r : StreamKill.Request) (member : Member a.q r)
      (off : Nat) (aligned : off % 8 = 0) (fits : off+8 ≤ 368) :
      a.readWord (a.stream r + word off)
  | rowField (r : StreamKill.Request) (member : Member a.q r)
      (present : word (StreamFree.gossip r.free) ≠ 0) (off : Nat)
      (aligned : off % 8 = 0) (fits : off+8 ≤ 184) : a.readWord (a.row r + word off)
  | start : a.readWord (a.actions+8)
  | used : a.readWord (a.actions+16)

end Libp2p.ConnTeardown
