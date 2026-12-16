import Reference.OnPartialScore
import Requirements.ScoreDelivery
import Requirements.ScoreInvalid

namespace Libp2p.OnPartialScore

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
  decision : q.decision = 1 ∨ q.decision = 2

structure Inputs (load : Word → Word) (p a : Word) (q : Request) : Prop where
  handle : load (a+272) = q.handle
  decision : load (a+280) = q.decision
  count : load (p+1336) = word q.peers.count
  start : load (p+1328) = word q.peers.start
  header : index q < q.peers.count → load (peerAddr p q) = q.header (row q)

end Libp2p.OnPartialScore
