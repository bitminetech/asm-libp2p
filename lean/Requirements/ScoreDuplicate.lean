import Reference.ScoreDuplicate
import Requirements.ScoreDelivery
import Requirements.ScoreInvalid

namespace Libp2p.ScoreDuplicate

structure Valid (q : Request) : Prop where
  bounds : q.extent < 2^64
  header : 1368 ≤ q.extent
  table : TopicAt.Layout q.extent q.start q.topics
  grid : PeerTopicAt.Layout q.extent q.matrix q.peers q.topics
  disjoint : q.start + q.topics * 456 ≤ q.matrix
  peer : q.peer < q.peers
  peerFits : q.peer < 65536
  topic : q.topic < q.topics
  topicFits : q.topic < 2^32
  seenAligned : q.seen % 8 = 0
  afterGrid : q.matrix + q.peers * q.topics * 64 ≤ q.seen
  seenExtent : q.seen + 96 ≤ q.extent
  capacity : q.entries.length ≤ 12
  status : q.status.toNat ≤ 3

def topicAddr (p : Word) (q : Request) := p + (word q.topic * 456 + word q.start)

structure Inputs (load : Word → Word) (p a : Word) (q : Request) : Prop where
  peer : load a = word q.peer
  count : load (a+8) = count q
  present : q.status = 0 → load (a+16) = member q
  offset : load (a+24) = word q.seen
  now : load (a+32) = q.now
  status : load (seenAddr p q+48) = q.status
  validated : load (seenAddr p q+56) = q.validated
  combined : load (seenAddr p q+64) = packed q
  start : load (p+1344) = word q.start
  window : load (topicAddr p q+416) = q.window
  entries : ∀ i e, q.entries[i]? = some e →
    ((load (seenAddr p q+72+word (i/4*8)) >>> (16*(i%4))).setWidth 16) = e

end Libp2p.ScoreDuplicate
