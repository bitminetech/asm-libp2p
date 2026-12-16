import Reference.GSSendGraft
import Reference.PeerAt
import Reference.TopicAt
import Reference.PeerTopicAt

namespace Libp2p.MeshAdd

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  graft : GSSendGraft.Request
  peers : Nat
  topics : Nat
  peerStart : Nat
  topicStart : Nat
  matrix : Nat
  peer : Nat
  topic : Nat
  now : Word
  membership : Word
  mesh : Word

def peerOffset (q : Request) := word q.peer * 184 + word q.peerStart
def topicOffset (q : Request) := word q.topic * 456 + word q.topicStart
def cellOffset (q : Request) :=
  (word q.peer * word q.topics + word q.topic) * 64 + word q.matrix
def cell (p : Word) (q : Request) := p + cellOffset q
def topicSlot (p : Word) (q : Request) := p + topicOffset q

/-- Membership takes effect even when the RPC allocator subsequently skips the send. -/
def joinMesh {M : Type} (write : M → Word → Word → M) (p a : Word) (q : Request) (m : M) :=
  let m := write m (cell p q) (q.membership ||| 2)
  let m := write m (cell p q+8) q.now
  let m := write m (topicSlot p q+288) (q.mesh+1)
  let m := write m (a+40) (peerOffset q)
  write m (a+48) (topicOffset q)

def reference {M : Type} (write : M → Word → Word → M)
    (send : GSSendGraft.Request → M → M) (p a : Word) (q : Request) (m : M) :=
  send q.graft (joinMesh write p a q m)

end Libp2p.MeshAdd
