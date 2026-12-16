import Reference.MeshAdd
import Requirements.GSSendGraft

namespace Libp2p.MeshAdd

structure Valid (q : Request) : Prop where
  graft : GSSendGraft.Valid q.graft
  peers : PeerAt.Layout q.graft.heap.start q.peerStart q.peers
  topics : TopicAt.Layout q.graft.heap.start q.topicStart q.topics
  matrix : PeerTopicAt.Layout q.graft.heap.start q.matrix q.peers q.topics
  separate : q.peerStart + q.peers * 184 ≤ q.topicStart ∧ q.topicStart + q.topics * 456 ≤ q.matrix
  peer : q.peer < q.peers
  topic : q.topic < q.topics
  absent : q.membership &&& 2 = 0
  count : q.mesh.toNat < q.peers
  peerSlot : q.graft.push.peer = PeerAt.slotOffset q.peerStart q.peer
  topicSlot : q.graft.topic = word (TopicAt.slotOffset q.topicStart q.topic)

structure Inputs (read : Word → Word) (p a : Word) (q : Request) : Prop where
  peer : read a = word q.peer
  topic : read (a+8) = word q.topic
  now : read (a+16) = q.now
  peers : read (p+1328) = word q.peerStart
  topics : read (p+1344) = word q.topicStart
  count : read (p+1352) = word q.topics
  matrix : read (p+1360) = word q.matrix
  flags : read (cell p q) = q.membership
  mesh : read (topicSlot p q+288) = q.mesh

def Outcome (q : Request) :=
  peerOffset q = word q.graft.push.peer ∧ topicOffset q = q.graft.topic ∧
  cellOffset q = word (PeerTopicAt.slotOffset q.matrix q.topics q.peer q.topic) ∧
  (q.mesh+1).toNat = q.mesh.toNat+1 ∧ GSSendGraft.Outcome q.graft

end Libp2p.MeshAdd
