import Reference.ScoreInvalid

namespace Libp2p.ScoreInvalid

structure Valid (q : Request) : Prop where
  bounds : q.size < 2^64
  table : TopicAt.Layout q.size q.start q.topics
  grid : PeerTopicAt.Layout q.size q.matrix q.peers q.topics
  disjoint : q.start + q.topics * 456 ≤ q.matrix
  peer : q.peer < q.peers
  topic : q.topic < q.topics

def Inputs (load : Word → Word) (p a : Word) (q : Request) :=
  load a = word q.peer ∧ load (a+8) = word q.topic ∧ load (a+16) = 1 ∧
  load (p+920) = q.scoring ∧ load (p+1344) = word q.start ∧
  load (p+1352) = word q.topics ∧ load (p+1360) = word q.matrix ∧
  load (topicSlot p q) = q.used ∧ load (topicSlot p q+8) = q.flags ∧
  load (cell p q) = q.old

def Outcome (q : Request) :=
  active q ↔ enabled q ∧ occupied q ∧ configured q

end Libp2p.ScoreInvalid
