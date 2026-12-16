import Reference.ScoreDelivery

namespace Libp2p.ScoreValid

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Profile := BehaviourPenalty.Profile

structure Config where
  size : Nat
  topics : Nat
  peers : Nat
  start : Nat
  matrix : Nat
  topic : Nat
  scoring : Word
  used : Word
  flags : Word

/-- The value is read immediately before this delivery, including prior updates to that slot. -/
structure Delivery where
  peer : Nat
  firstCredit : Word
  membership : Word
  firstCount : Word
  firstCap : Word
  meshCount : Word
  meshCap : Word

structure Request where
  cfg : Config
  rows : List Delivery

def charge (c : Config) (x : Delivery) : ScoreDelivery.Request :=
  ⟨c.size,c.topics,c.peers,c.start,c.matrix,x.peer,c.topic,c.scoring,c.used,c.flags,x.firstCredit,
    x.membership,x.firstCount,x.firstCap,x.meshCount,x.meshCap⟩

def active (c : Config) := Params.active c.used c.flags c.scoring
instance (c : Config) : Decidable (active c) := by unfold active Params.active; infer_instance

def first (a : Word) := a+22
def initRequest {M : Type} (write : M → Word → Word → M) (input : Word)
    (c : Config) (m : M) :=
  write (write m (input+8) (word c.topic)) (input+16) 1

def prepare {M : Type} (write : M → Word → Word → M) (input cursor : Word)
    (x : Delivery) (xs : List Delivery) (m : M) :=
  let m := write m (input-16) (cursor+2)
  let m := write m (input-8) (word xs.length)
  write m input (word x.peer)

def applyOne {M : Type} (profile : Profile) (c : Config) (write : M → Word → Word → M)
    (state input : Word) (enter : M → M) (cursor : Word) (x : Delivery)
    (xs : List Delivery) (m : M) :=
  ScoreDelivery.reference profile write state (charge c x)
    (enter (prepare write input cursor x xs m))

def reference {M : Type} (profile : Profile) (c : Config) (write : M → Word → Word → M)
    (state input : Word) (enter : M → M) : Word → List Delivery → M → M
  | _, [], m => m
  | cursor, x :: xs, m =>
    reference profile c write state input enter (cursor+2) xs
      (write (applyOne profile c write state input enter cursor x xs m) (input+16) 0)

def flags {F : Type} (step : F → ScoreDelivery.Request → F) (c : Config) :
    List Delivery → F → F
  | [], f => f
  | x :: xs, f => flags step c xs (step f (charge c x))

end Libp2p.ScoreValid
