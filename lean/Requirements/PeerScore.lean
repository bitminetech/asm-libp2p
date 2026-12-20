import Reference.PeerScore
import Reference.PeerIdx
import Reference.PeerTopicAt

namespace Libp2p.PeerScore

structure Args where
  state : Word
  now : Word
  output : Word
  extent : Nat
  peers : Nat
  index : Nat
  table : Nat
  rows : Nat
  q : Request

def covers (p : Word) (size : Nat) (x : Word) := ∃ i, i < size ∧ x = p + word i
def disjoint (p : Word) (size : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p size x → ¬covers r n x
def Args.peer (a : Args) := a.state + word (PeerAt.slotOffset a.peers a.index)
def Args.topic (a : Args) (i : Nat) := a.state + word (TopicAt.slotOffset a.table i)
def Args.params (a : Args) (i : Nat) := a.state + word (Params.paramsOffset a.table i)
def Args.cell (a : Args) (i : Nat) :=
  a.state + word (PeerTopicAt.slotOffset a.rows a.q.topicCount a.index i)
def Args.data (a : Args) (x : Word) :=
  covers a.state a.extent x ∨ covers a.now 8 x ∨ covers a.output 8 x
def Args.readable (a : Args) (p : Word) (width : Nat) :=
  (∃ i, i + width ≤ a.extent ∧ p = a.state + word i) ∨ (p = a.now ∧ width = 8)

structure Geometry (a : Args) : Prop where
  stateRange : a.state.toNat + a.extent < 2^64
  stateAligned : a.state.toNat % 8 = 0
  timeRange : a.now.toNat + 8 ≤ 2^64
  timeAligned : a.now.toNat % 8 = 0
  outputRange : a.output.toNat + 8 ≤ 2^64
  outputAligned : a.output.toNat % 8 = 0
  stateApart : disjoint a.output 8 a.state a.extent
  timeApart : disjoint a.output 8 a.now 8
  peers : PeerAt.Layout a.extent a.peers a.q.entries.length
  topics : TopicAt.Layout a.extent a.table a.q.topicCount
  rows : PeerTopicAt.Layout a.extent a.rows a.q.entries.length a.q.topicCount
  peer : a.index < a.q.entries.length

structure TopicData (read : Word → Word) (t : Topic) (topic params cell : Word) : Prop where
  used : read topic = t.used
  flags : read (topic+8) = t.flags
  weight : read params = t.weight
  timeWeight : read (params+8) = t.timeWeight
  quantum : read (params+16) = t.quantum
  timeCap : read (params+24) = t.timeCap
  firstWeight : read (params+32) = t.firstWeight
  meshWeight : read (params+56) = t.meshWeight
  threshold : read (params+72) = t.threshold
  activation : read (params+88) = t.activation
  failureWeight : read (params+104) = t.failureWeight
  invalidWeight : read (params+120) = t.invalidWeight
  membership : read cell = t.membership
  graft : read (cell+8) = t.graft
  first : read (cell+24) = t.first
  deliveries : read (cell+32) = t.deliveries
  failure : read (cell+40) = t.failure
  invalid : read (cell+48) = t.invalid

def keyAt (read : Word → Word) (p : Word) : IpCount.Key :=
  ⟨read (p+96),read (p+104),read (p+112)⟩

def records (read : Word → Word) (phase : Word → BitVec 32) (state : Word)
    (cursor : Nat) : List IpCount.Entry → Prop
  | [] => True
  | e::rest =>
    let p := state + word cursor
    (⟨phase (p+4),keyAt read p⟩ : IpCount.Entry) = e ∧
      records read phase state (cursor+184) rest

structure Inputs (a : Args) (read : Word → Word) (phase : Word → BitVec 32) : Prop where
  sizeWord : (read a.state).toNat = a.extent
  now : read a.now = a.q.now
  peers : read (a.state+1328) = word a.peers
  peerCount : read (a.state+1336) = word a.q.entries.length
  table : read (a.state+1344) = word a.table
  topicCount : read (a.state+1352) = word a.q.topicCount
  rows : read (a.state+1360) = word a.rows
  app : read (a.peer+120) = a.q.app
  behaviour : read (a.peer+128) = a.q.behaviour
  address : keyAt read a.peer = a.q.address
  entries : records read phase a.state a.peers a.q.entries
  topic : ∀ i, i < a.q.topicCount → TopicData read (a.q.topic i) (a.topic i) (a.params i) (a.cell i)
  scoring : read (a.state+920) = a.q.scoring
  appWeight : read (a.state+992) = a.q.appWeight
  ipWeight : read (a.state+1000) = a.q.ipWeight
  ipThreshold : read (a.state+1008) = a.q.ipThreshold
  behaviourWeight : read (a.state+1016) = a.q.behaviourWeight
  behaviourThreshold : read (a.state+1024) = a.q.behaviourThreshold
  cap : read (a.state+1040) = a.q.cap

/-- The peer and its address are borrowed subranges of the state input.
    The clock is a separate immutable word. -/
def instructionBound (q : Request) : Nat :=
  256 + 256*q.topicCount + 32*q.entries.length

end Libp2p.PeerScore
