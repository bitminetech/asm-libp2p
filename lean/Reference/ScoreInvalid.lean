import Reference.BehaviourPenalty
import Reference.Params
import Reference.PeerTopicAt

namespace Libp2p.ScoreInvalid

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  size : Nat
  topics : Nat
  peers : Nat
  start : Nat
  matrix : Nat
  peer : Nat
  topic : Nat
  scoring : Word
  used : Word
  flags : Word
  old : Word

def enabled (q : Request) := q.scoring ≠ 0
def occupied (q : Request) := q.used ≠ 0
def configured (q : Request) := q.flags &&& 2 ≠ 0
def active (q : Request) := Params.active q.used q.flags q.scoring

instance (q : Request) : Decidable (enabled q) := by unfold enabled; infer_instance
instance (q : Request) : Decidable (occupied q) := by unfold occupied; infer_instance
instance (q : Request) : Decidable (configured q) := by unfold configured; infer_instance
instance (q : Request) : Decidable (active q) := by unfold active Params.active; infer_instance

def topicSlot (p : Word) (q : Request) := p + (word q.topic * 456 + word q.start)
def cell (p : Word) (q : Request) :=
  p + ((word q.peer * word q.topics + word q.topic) * 64 + word q.matrix) + 48

def increment (f : BehaviourPenalty.Profile) (q : Request) := BehaviourPenalty.update f q.old 1

def reference {M : Type} (f : BehaviourPenalty.Profile) (store : M → Word → Word → M)
    (p : Word) (q : Request) (m : M) :=
  if active q then store m (cell p q) (increment f q).1 else m

def route {α : Type} (q : Request) (start topic flags skip update : List α) :=
  start ++ (if enabled q then topic ++
    (if occupied q then flags ++ (if configured q then update else skip) else skip) else skip)

end Libp2p.ScoreInvalid
