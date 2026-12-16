import Reference.Peer
import Reference.TopicFind
import Reference.ScoreDelivery
import Reference.ScoreInvalid

namespace Libp2p.OnPartialScore

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Profile := BehaviourPenalty.Profile

structure Request where
  peers : Peer.Geometry
  header : Nat → Word
  handle : Word
  key : TopicFind.Request
  decision : Word
  matrix : Nat
  scoring : Word
  used : Word
  flags : Word
  membership : Word
  firstCount : Word
  firstCap : Word
  meshCount : Word
  meshCap : Word
  invalid : Word

def index (q : Request) := Slot.Handle.index q.handle
def row (q : Request) := q.peers.start + index q * Peer.stride
def topic (q : Request) := TopicFind.reference q.key
def connected (q : Request) := Peer.lookup q.peers q.header q.handle ≠ 0
def found (q : Request) := topic q ≠ TopicFind.sentinel
def accept (q : Request) := q.decision = 1
instance (q : Request) : Decidable (connected q) := by unfold connected; infer_instance
instance (q : Request) : Decidable (found q) := by unfold found; infer_instance
instance (q : Request) : Decidable (accept q) := by unfold accept; infer_instance

def delivery (q : Request) : ScoreDelivery.Request :=
  ⟨q.key.extent,q.key.entries.length,q.peers.count,q.key.table,q.matrix,index q,(topic q).toNat,
    q.scoring,q.used,q.flags,1,q.membership,q.firstCount,q.firstCap,q.meshCount,q.meshCap⟩

def reject (q : Request) : ScoreInvalid.Request :=
  ⟨q.key.extent,q.key.entries.length,q.peers.count,q.key.table,q.matrix,index q,(topic q).toNat,
    q.scoring,q.used,q.flags,q.invalid⟩

def reference {M : Type} (profile : Profile) (write : M → Word → Word → M)
    (p : Word) (q : Request) (m : M) :=
  if connected q ∧ found q then
    if accept q then ScoreDelivery.reference profile write p (delivery q) m
    else ScoreInvalid.reference profile write p (reject q) m
  else m

end Libp2p.OnPartialScore
