import Reference.OnUnsubscribe
import Requirements.PruneTo
import Requirements.MeshRemove
import Requirements.GSAnnounce

namespace Libp2p.OnUnsubscribe

structure Args where
  input : Word
  state : Word
  now : Word
  extent : Nat
  peerStart : Nat
  topicStart : Nat
  matrix : Nat
  q : Request

def covers (p : Word) (size : Nat) (x : Word) := ∃ i, i < size ∧ x = p + word i
def disjoint (p : Word) (size : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p size x → ¬covers r n x

def Args.source (a : Args) := a.input+24
def Args.cursor (a : Args) (n : Nat) := a.source + word n
def Args.topics (a : Args) := a.state + word a.topicStart
def Args.topic (a : Args) (i : Nat) := a.topics + word (456 * i)
def Args.stride (a : Args) := word a.q.count <<< 6
def Args.cell (a : Args) (i j : Nat) :=
  a.state + word a.matrix + (word i <<< 6) + word j * a.stride
def Args.buffers (a : Args) : List (Word × Nat) :=
  [(a.input,24+a.q.name.length),(a.state,a.extent),(a.now,8)]
def Args.data (a : Args) (x : Word) := ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x
def Args.writes (a : Args) := covers a.state a.extent

def active (q : Request) (i : Nat) := target q = some i ∧ subscribed (q.topic i)

structure RowValid (a : Args) (i j : Nat) (m : Member) : Prop where
  prune : PruneTo.Valid m.prune
  size : m.prune.prune.heap.extent = a.extent
  start : m.prune.peerStart = a.peerStart
  offset : m.prune.topicStart = a.topicStart
  matrix : m.prune.matrix = a.matrix
  peers : m.prune.peers = a.q.peers
  count : m.prune.topics = a.q.count
  peer : m.prune.peer = j
  topic : m.prune.topic = i
  name : m.prune.prune.name = a.q.name
  now : m.prune.now = a.q.now
  duration : m.prune.duration = a.q.duration
  mesh : m.leave.mesh ≠ 0
  scoring : m.leave.departure.scoring = a.q.scoring
  used : m.leave.departure.used = (a.q.topic i).used
  flags : m.leave.departure.flags = cleared (a.q.topic i)
  time : m.leave.departure.now = a.q.now

structure Announcement (a : Args) (i : Nat) (x : GSAnnounce.Request) : Prop where
  valid : GSAnnounce.Valid x
  start : x.start = word a.peerStart
  count : x.rows.length = a.q.peers
  topic : x.topic = a.topic i - a.state
  subscribe : x.subscribe = false
  flags : x.flags = cleared (a.q.topic i)
  size : x.size = a.extent
  names : ∀ r ∈ x.rows, GSAnnounce.decision r ≠ 0 → r.name = a.q.name

structure Geometry (a : Args) : Prop where
  input : 0 < a.q.name.length ∧ a.q.name.length ≤ 256
  count : a.q.count ≤ 4096
  peers : a.q.peers ≤ 65535
  names : ∀ i, i < a.q.count → (a.q.topic i).used ≠ 0 → (a.q.topic i).name.length ≤ 256
  layout : 2048 ≤ a.peerStart ∧ a.peerStart + 184*a.q.peers ≤ a.topicStart ∧
    a.topicStart + 456*a.q.count ≤ a.matrix ∧ a.matrix + 64*a.q.count*a.q.peers ≤ a.extent
  cells : ∀ i, active a.q i → ∀ j, j < a.q.peers → ∀ x, covers (a.cell i j) 64 x → a.writes x
  rows : ∀ i, active a.q i → ∀ j, j < a.q.peers → joined (a.q.row j) → RowValid a i j (a.q.row j)
  announce : ∀ i, active a.q i → Announcement a i a.q.announce
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2

def inputByte (q : Request) (j : Nat) := q.name[j]?.getD 0
def rowByte (q : Request) (i j : Nat) := (q.topic i).name[j]?.getD 0

structure Inputs (a : Args) (read : Word → Word) (byteAt : Word → Byte) : Prop where
  size : read (a.input+16) = word a.q.name.length
  payload : ∀ j, j < a.q.name.length → byteAt (a.cursor j) = inputByte a.q j
  table : read (a.state+1344) = word a.topicStart
  count : read (a.state+1352) = word a.q.count
  start : read (a.state+1328) = word a.peerStart
  peers : read (a.state+1336) = word a.q.peers
  matrix : read (a.state+1360) = word a.matrix
  duration : read (a.state+840) = a.q.duration
  scoring : read (a.state+920) = a.q.scoring
  time : read a.now = a.q.now
  used : ∀ i, i < a.q.count → read (a.topic i) = (a.q.topic i).used
  flags : ∀ i, i < a.q.count → read (a.topic i+8) = (a.q.topic i).flags
  sizes : ∀ i, i < a.q.count → (a.q.topic i).used ≠ 0 → read (a.topic i+16) = word (a.q.topic i).name.length
  names : ∀ i, i < a.q.count → (a.q.topic i).used ≠ 0 → ∀ j, j < (a.q.topic i).name.length →
    byteAt (a.topic i+32+word j) = rowByte a.q i j
  counters : ∀ i, active a.q i → read (a.topic i+312) = (a.q.topic i).peers ∧
    read (a.topic i+288) = (a.q.topic i).mesh ∧ read (a.topic i+296) = (a.q.topic i).fanout
  members : ∀ i, active a.q i → ∀ j, j < a.q.peers →
    read (a.cell i j) = (a.q.row j).leave.departure.member

end Libp2p.OnUnsubscribe
