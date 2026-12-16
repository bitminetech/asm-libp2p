import Reference.GSSendPrune
import Reference.BackoffSecs
import Reference.PeerAt
import Reference.TopicAt
import Reference.PeerTopicAt

namespace Libp2p.PruneTo

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  prune : GSSendPrune.Request
  peers : Nat
  topics : Nat
  peerStart : Nat
  topicStart : Nat
  matrix : Nat
  peer : Nat
  topic : Nat
  now : Word
  duration : Word
  previous : Word

def peerOffset (q : Request) := word q.peer * 184 + word q.peerStart
def topicOffset (q : Request) := word q.topic * 456 + word q.topicStart
def cellOffset (q : Request) :=
  (word q.peer * word q.topics + word q.topic) * 64 + word q.matrix
def cell (p : Word) (q : Request) := p + cellOffset q
def topicSlot (p : Word) (q : Request) := p + topicOffset q

def deadline (q : Request) := if q.now+q.duration < q.previous then q.previous else q.now+q.duration
def seconds (q : Request) := word (BackoffSecs.seconds q.duration.toNat)

/-- Extend the local backoff before the allocation and queue attempt. -/
def extendBackoff {M : Type} (write : M → Word → Word → M) (p f : Word) (q : Request) (m : M) :=
  let m := write m (cell p q+16) (deadline q)
  let m := write m (f+72) (peerOffset q)
  let m := write m (f+80) (topicOffset q)
  write m (f+24) q.duration

def reference {M : Type} (write : M → Word → Word → M)
    (convert : Word → M → M) (send : GSSendPrune.Request → M → M) (p f : Word) (q : Request) (m : M) :=
  send q.prune (convert (seconds q) (extendBackoff write p f q m))

end Libp2p.PruneTo
