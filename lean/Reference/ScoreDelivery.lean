import Reference.BehaviourPenalty
import Reference.Params
import Reference.PeerTopicAt

namespace Libp2p.ScoreDelivery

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
  first : Word
  membership : Word
  firstCount : Word
  firstCap : Word
  meshCount : Word
  meshCap : Word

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
  p + ((word q.peer * word q.topics + word q.topic) * 64 + word q.matrix)


abbrev Profile := BehaviourPenalty.Profile
abbrev Exceptions := BehaviourPenalty.Exceptions

def magnitude (x : Word) := x &&& 0x7fffffffffffffff#64
def nan (x : Word) : Bool := magnitude x > 0x7ff0000000000000#64
def signaling (x : Word) := nan x && (x &&& 0x0008000000000000#64) == 0
def zero (x : Word) := magnitude x == 0
def quiet (x : Word) := x ||| 0x0008000000000000#64
def denormal (x : Word) := !zero x && magnitude x < 0x0010000000000000#64

/-- In binary64 the exponent and fraction order magnitudes lexicographically.
    For opposite signs the negative operand wins, including negative zero. -/
def less (a b : Word) : Bool :=
  if a.msb != b.msb then a.msb
  else if a.msb then magnitude b < magnitude a
  else magnitude a < magnitude b

def minimum (p : Profile) (a b : Word) : Word :=
  if nan a || nan b then
    match p with
    | .riscv64 => 0x7ff8000000000000
    | .x86_64 => if nan a then quiet a else quiet b
    | .arm64 =>
      if signaling a then quiet a else if signaling b then quiet b else if nan a then a else b
  else if less a b then a else b

def minimumFlags (p : Profile) (a b : Word) : Exceptions :=
  { invalid := signaling a || signaling b
    denormalOperand := p == .x86_64 && !(nan a || nan b) && (denormal a || denormal b) }

def increase (p : Profile) (counter : Word) := BehaviourPenalty.update p counter 1
def capped (p : Profile) (counter cap : Word) := minimum p (increase p counter).1 cap
def inMesh (q : Request) := q.membership &&& 2 ≠ 0
instance (q : Request) : Decidable (inMesh q) := by unfold inMesh; infer_instance

def firstStep {M : Type} (p : Profile) (write : M → Word → Word → M) (base : Word) (q : Request) (m : M) :=
  if q.first = 0 then m else write m (cell base q + 24) (capped p q.firstCount q.firstCap)

def meshStep {M : Type} (p : Profile) (write : M → Word → Word → M) (base : Word) (q : Request) (m : M) :=
  if inMesh q then write m (cell base q + 32) (capped p q.meshCount q.meshCap) else m

def reference {M : Type} (p : Profile) (write : M → Word → Word → M) (base : Word) (q : Request) (m : M) :=
  if active q then meshStep p write base q (firstStep p write base q m) else m

def accrue {F : Type} (p : Profile) (raise : F → Exceptions → F) (f : F) (old cap : Word) : F :=
  let addition := increase p old
  raise (raise f addition.2) (minimumFlags p addition.1 cap)

def flags {F : Type} (p : Profile) (raise : F → Exceptions → F) (q : Request) (f : F) :=
  if active q then
    let f := if q.first = 0 then f else accrue p raise f q.firstCount q.firstCap
    if inMesh q then accrue p raise f q.meshCount q.meshCap else f
  else f

def route {α : Type} (q : Request) (start topic flags skip update : List α) :=
  start ++ (if enabled q then topic ++
    (if occupied q then flags ++ (if configured q then update else skip) else skip) else skip)

end Libp2p.ScoreDelivery
