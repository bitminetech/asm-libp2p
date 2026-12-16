import Reference.PruneTo
import Requirements.GSSendPrune

namespace Libp2p.PruneTo

structure Valid (q : Request) : Prop where
  prune : GSSendPrune.Valid q.prune
  peers : PeerAt.Layout q.prune.heap.start q.peerStart q.peers
  topics : TopicAt.Layout q.prune.heap.start q.topicStart q.topics
  matrix : PeerTopicAt.Layout q.prune.heap.start q.matrix q.peers q.topics
  separate : q.peerStart + q.peers * 184 ≤ q.topicStart ∧ q.topicStart + q.topics * 456 ≤ q.matrix
  peer : q.peer < q.peers
  topic : q.topic < q.topics
  fits : q.now.toNat + q.duration.toNat < 2^64
  seconds : q.prune.seconds = seconds q
  peerSlot : q.prune.push.peer = PeerAt.slotOffset q.peerStart q.peer
  topicSlot : q.prune.topic = word (TopicAt.slotOffset q.topicStart q.topic)

structure Inputs (read : Word → Word) (p a : Word) (q : Request) : Prop where
  peer : read a = word q.peer
  topic : read (a+8) = word q.topic
  now : read (a+16) = q.now
  peers : read (p+1328) = word q.peerStart
  topics : read (p+1344) = word q.topicStart
  count : read (p+1352) = word q.topics
  matrix : read (p+1360) = word q.matrix
  duration : read (a+24) = q.duration
  previous : read (cell p q+16) = q.previous

def Outcome (q : Request) :=
  peerOffset q = word q.prune.push.peer ∧ topicOffset q = q.prune.topic ∧
  cellOffset q = word (PeerTopicAt.slotOffset q.matrix q.topics q.peer q.topic) ∧
  (deadline q).toNat = max q.previous.toNat (q.now.toNat+q.duration.toNat) ∧
  q.prune.seconds.toNat = BackoffSecs.seconds q.duration.toNat ∧ GSSendPrune.Outcome q.prune

end Libp2p.PruneTo
