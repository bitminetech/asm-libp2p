import Reference.RpcMsg
import Requirements.PbNext
import Requirements.ScoreInvalid
import Requirements.HeapAlloc

namespace Libp2p.RpcMsg

structure Args where
  state : Word
  input : Word
  actions : Word
  now : Word
  q : Request

def covers (p : Word) (size : Nat) (x : Word) := ∃ i, i < size ∧ x = p + word i
def disjoint (p : Word) (size : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p size x → ¬covers r n x
def Args.extent (a : Args) := a.q.extent
def Args.buffers (a : Args) : List (Word × Nat) :=
  [(a.state,a.extent),(a.input,24),(a.actions,a.q.capacity),(a.now,8)]
def Args.data (a : Args) (x : Word) := ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x
def Args.writes (a : Args) (x : Word) :=
  covers a.state a.extent x ∨ covers a.actions a.q.capacity x

def Args.peer (a : Args) := a.state + word (a.q.peers + a.q.peer*184)
def Args.topic (a : Args) (i : Nat) := a.state + word (a.q.table + i*456)
def Args.sub (a : Args) (i : Nat) :=
  a.state + word (a.q.subscriptions + (a.q.peer*a.q.entries.length+i)*64)
def Args.dest (a : Args) := a.actions + word (a.q.first+a.q.count)

structure Geometry (a : Args) : Prop where
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2
  header : 2008 ≤ a.extent
  small : a.extent < 2^64
  packet : a.q.offset + a.q.bytes.length ≤ a.extent
  index : a.q.peer < 2^32
  peers : a.q.peers + (a.q.peer+1)*184 ≤ a.extent
  peerAligned : a.q.peers % 8 = 0
  table : a.q.table + a.q.entries.length*456 ≤ a.extent
  tableAligned : a.q.table % 8 = 0
  rows : ∀ e ∈ a.q.entries, e.data.size = 256
  limit : a.q.entries.length ≤ 4096
  subscriptions : a.q.subscriptions + ((a.q.peer+1)*a.q.entries.length)*64 ≤ a.extent
  subAligned : a.q.subscriptions % 8 = 0
  list : ShellEvent.Valid ⟨a.q.capacity,a.q.first,a.q.count,0,16⟩
  grid : PeerTopicAt.Layout a.extent a.q.subscriptions a.q.peerCount a.q.entries.length
  topics : TopicAt.Layout a.extent a.q.table a.q.entries.length
  tables : a.q.table + a.q.entries.length*456 ≤ a.q.subscriptions
  peer : a.q.peer < a.q.peerCount
  pending : 2008 ≤ a.q.pending
  pendingAligned : a.q.pending % 8 = 0
  pendingLimit : a.q.heads.length ≤ AllocSlot.capacity
  pendingSpan : a.q.pending + a.q.heads.length*96 ≤ a.q.heap.start
  heap : HeapAlloc.Valid a.q.heap
  heapStart : 2008 ≤ a.q.heap.start
  heapEnd : a.q.heap.extent ≤ a.extent
  packetStart : 2008 ≤ a.q.offset
  packetFree : ∀ k, 6 ≤ k → k ≤ a.q.heap.top → ∀ pos, a.q.heap.first k = some pos →
    ∀ n, n = pos ∨ a.q.heap.next pos = some n →
    disjoint (a.state+word a.q.offset) a.q.bytes.length (a.state+word (a.q.heap.start+n)) (2^k)

structure Inputs (a : Args) (read : Word → Word) (byte : Word → Byte) : Prop where
  peer : read a.input = word a.q.peer
  offset : read (a.input+8) = word a.q.offset
  length : read (a.input+16) = word a.q.bytes.length
  peers : read (a.state+1328) = word a.q.peers
  generation : read a.peer = a.q.generation
  entries : read (a.state+1352) = word a.q.entries.length
  table : read (a.state+1344) = word a.q.table
  subscriptions : read (a.state+1360) = word a.q.subscriptions
  rows : TopicFind.TableAt read byte (a.topic 0) a.q.entries
  topicFlags : ∀ i < a.q.entries.length, read (a.topic i+8) = a.q.topicFlags i
  invalidCount : ∀ i < a.q.entries.length, read (ScoreInvalid.cell a.state (score a.q i)) = a.q.invalidCount i
  scoring : read (a.state+920) = a.q.scoring
  limit : read (a.state+696) = a.q.limit
  now : read a.now = a.q.now
  pending : read (a.state+1424) = word a.q.pending
  countPending : read (a.state+1432) = word a.q.heads.length
  heads : ∀ i (hi : i < a.q.heads.length), read (a.state + slot a.q i) = a.q.heads[i]
  heapStart : read (a.state+1464) = word a.q.heap.start
  capacityHeap : read (a.state+1472) = word a.q.heap.capacity
  used : read (a.state+1976) = word a.q.heap.used
  firstFree : ∀ k, 6 ≤ k → k ≤ a.q.heap.top → read (a.state+word (HeapAlloc.head k)) = HeapAlloc.link (a.q.heap.first k)
  nextFree : ∀ k, 6 ≤ k → k ≤ a.q.heap.top → ∀ pos, a.q.heap.first k = some pos →
    read (a.state+word (a.q.heap.start+pos+8)) = HeapAlloc.link (a.q.heap.next pos)
  bytes : ∀ i < a.q.bytes.length, byte (a.state+word a.q.offset+word i) = (a.q.bytes[i]?.getD 0).toBitVec
  capacity : read a.actions = word a.q.capacity
  first : read (a.actions+8) = word a.q.first
  count : read (a.actions+16) = word a.q.count

def Args.readWord (a : Args) (p : Word) := ∀ x, covers p 8 x → a.data x
def Args.editWord (a : Args) (p : Word) := ∀ x, covers p 8 x → a.writes x

end Libp2p.RpcMsg
