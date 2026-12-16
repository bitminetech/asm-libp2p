import Reference.SeenDelivered
import Reference.ScoreDelivery
import Reference.ScoreInvalid

namespace Libp2p.ScoreDuplicate

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Profile := BehaviourPenalty.Profile

structure Request where
  extent : Nat
  topics : Nat
  peers : Nat
  start : Nat
  matrix : Nat
  peer : Nat
  topic : Nat
  seen : Nat
  entries : List (BitVec 16)
  status : Word
  now : Word
  validated : Word
  window : Word
  scoring : Word
  used : Word
  flags : Word
  membership : Word
  firstCount : Word
  firstCap : Word
  meshCount : Word
  meshCap : Word
  invalid : Word

def delivery (q : Request) : ScoreDelivery.Request :=
  ⟨q.extent,q.topics,q.peers,q.start,q.matrix,q.peer,q.topic,
    q.scoring,q.used,q.flags,0,q.membership,q.firstCount,q.firstCap,q.meshCount,q.meshCap⟩

def reject (q : Request) : ScoreInvalid.Request :=
  ⟨q.extent,q.topics,q.peers,q.start,q.matrix,q.peer,q.topic,
    q.scoring,q.used,q.flags,q.invalid⟩

def seenAddr (p : Word) (q : Request) := p + word q.seen
def count (q : Request) := word q.entries.length
def packed (q : Request) := word (q.topic + q.entries.length * 2^32)
def slot (p : Word) (q : Request) := seenAddr p q + (count q <<< 1) + 72
def member (q : Request) := SeenDelivered.membership (word q.peer) q.entries
def record (q : Request) := q.status = 0 ∧ member q = 0 ∧ q.entries.length < 12
def accept (q : Request) := q.status = 1 ∧ q.now - q.validated ≤ q.window
def penalize (q : Request) := q.status = 2
instance (q : Request) : Decidable (record q) := by unfold record; infer_instance
instance (q : Request) : Decidable (accept q) := by unfold accept; infer_instance
instance (q : Request) : Decidable (penalize q) := by unfold penalize; infer_instance

def appendPeer {M : Type} (write : M → Word → Word → M) (half : M → Word → BitVec 16 → M)
    (p : Word) (q : Request) (m : M) :=
  write (half m (slot p q) (BitVec.ofNat 16 q.peer)) (seenAddr p q + 64)
    (word (q.topic + (q.entries.length + 1) * 2^32))

def reference {M : Type} (profile : Profile) (write : M → Word → Word → M)
    (half : M → Word → BitVec 16 → M) (p : Word) (q : Request) (m : M) :=
  if record q then appendPeer write half p q m
  else if accept q then ScoreDelivery.reference profile write p (delivery q) m
  else if penalize q then ScoreInvalid.reference profile write p (reject q) m
  else m

end Libp2p.ScoreDuplicate
