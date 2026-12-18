import Reference.Decay
import Reference.Params

namespace Libp2p.ScoreDecay

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  extent : Nat
  peers : Nat
  peerCount : Nat
  topics : Nat
  topicCount : Nat
  rows : Nat
  scoring : Word
  peerHeader : Nat → Word
  used : Nat → Word
  flags : Nat → Word

def peer (q : Request) (i : Nat) := q.peers + i * 184
def topic (q : Request) (j : Nat) := q.topics + j * 456
def row (q : Request) (i j : Nat) := q.rows + (i * q.topicCount + j) * 64

structure Job where
  counter : Nat
  factor : Nat
  deriving DecidableEq, Repr

def behaviour (q : Request) (i : Nat) : Job := ⟨peer q i + 128,1032⟩

def counters (q : Request) (i j : Nat) : List Job :=
  [⟨row q i j + 24,topic q j + 360⟩,⟨row q i j + 32,topic q j + 384⟩,
   ⟨row q i j + 40,topic q j + 432⟩,⟨row q i j + 48,topic q j + 448⟩]

def byTopic (q : Request) (i j : Nat) : Nat → List Job
  | 0 => []
  | n+1 =>
    (if Params.active (q.used j) (q.flags j) q.scoring then counters q i j else []) ++
      byTopic q i (j+1) n

def byPeer (q : Request) (i : Nat) : Nat → List Job
  | 0 => []
  | n+1 =>
    (if q.peerHeader i >>> 32 = 0 then []
     else byTopic q i 0 q.topicCount ++ [behaviour q i]) ++ byPeer q (i+1) n

def jobs (q : Request) := byPeer q 0 q.peerCount

def applyJob {M : Type} (read : M → Nat → Word) (write : M → Nat → Word → M)
    (decay : Word → Word → Word → Word) (m : M) (job : Job) : M :=
  write m job.counter (decay (read m job.counter) (read m job.factor) (read m 976))

def reference {M : Type} (read : M → Nat → Word) (write : M → Nat → Word → M)
    (decay : Word → Word → Word → Word) (q : Request) (m : M) :=
  (jobs q).foldl (applyJob read write decay) m

end Libp2p.ScoreDecay
