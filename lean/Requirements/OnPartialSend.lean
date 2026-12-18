import Reference.OnPartialSend
import Reference.PeerTopicAt
import Reference.Params
import Requirements.GSSendPartial

namespace Libp2p.OnPartialSend

def peer (q : Request) := (q.handle <<< 32) >>> 32
def peerAddr (p : Word) (q : Request) := p + (peer q * 184 + word q.peers.start)
def expected (q : Request) := (q.handle >>> 32) + 0x100000000
def live (q : Request) := q.header (row q) = expected q

structure Valid (q : Request) : Prop where
  peers : Peer.Valid q.key.extent q.peers
  key : TopicFind.Valid q.key
  beforeTopics : q.peers.start + q.peers.count * 184 ≤ q.key.table
  matrix : PeerTopicAt.Layout q.key.extent q.matrix q.peers.count q.key.entries.length
  topics : TopicAt.Layout q.key.extent q.key.table q.key.entries.length
  separate : q.key.table + q.key.entries.length * 456 ≤ q.matrix
  lengths : q.metadata.length < 2^64 ∧ q.message.length < 2^64
  state : q.heap.extent = q.key.extent
  peer : ∀ f, (q.publish f).peer = row q
  packet : ∀ f, selection q = some f → GSSendPartial.Valid (packet q f)

def slotOffset (q : Request) := peer q * 184 + word q.peers.start
def topicAddr (p : Word) (q : Request) :=
  p + ((peer q * word q.key.entries.length + topic q) * 64 + word q.matrix)

def descriptor (a : Word) (q : Request) := a + offset (decide (includeMessage q))

structure Inputs (load : Word → Word) (p a : Word) (q : Request) : Prop where
  handle : load (a+272) = q.handle
  enabled : load (p+1216) = q.enabled
  message : load (a+280) = msg q
  metadata : load (a+288) = metaLen q
  topics : load (p+1352) = word q.key.entries.length
  matrix : load (p+1360) = word q.matrix
  capability : index q < q.peers.count → load (peerAddr p q+72) = q.flags
  membership : connected q → found q → load (topicAddr p q) = q.membership
  descriptors : ∀ f, selection q = some f → GSSendPartial.Descriptors load (a+offset f) (parts q f)
  count : load (p+1336) = word q.peers.count
  start : load (p+1328) = word q.peers.start
  header : index q < q.peers.count → load (peerAddr p q) = q.header (row q)

end Libp2p.OnPartialSend
