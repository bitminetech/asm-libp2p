import Reference.ScoreMeshLeave
import Reference.ScoreDelivery
import Reference.IpCount

namespace Libp2p.PeerScore

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Profile := BehaviourPenalty.Profile

/-- Inputs to the topic terms of the GossipSub v1.1 score. -/
structure Topic where
  used : Word
  flags : Word
  weight : Word
  timeWeight : Word
  quantum : Word
  timeCap : Word
  firstWeight : Word
  meshWeight : Word
  threshold : Word
  activation : Word
  failureWeight : Word
  invalidWeight : Word
  membership : Word
  graft : Word
  first : Word
  deliveries : Word
  failure : Word
  invalid : Word

structure Request where
  scoring : Word
  now : Word
  topicCount : Nat
  topic : Nat → Topic
  cap : Word
  app : Word
  appWeight : Word
  address : IpCount.Key
  entries : List IpCount.Entry
  ipThreshold : Word
  ipWeight : Word
  behaviour : Word
  behaviourThreshold : Word
  behaviourWeight : Word

namespace Binary64
open ScoreMeshLeave.Binary64
abbrev less := ScoreMeshLeave.Binary64.less
abbrev minimum := ScoreDelivery.minimum
def convert (n : Word) := (BehaviourPenalty.roundedCount n).1

def add (p : Profile) (a b : Word) : Word :=
  match p with
  | .arm64 => Arm64.fpAdd64 a b
  | .x86_64 => (X86.SoftFloat.faddsub X86.SoftFloat.binary64 0 false a b).1
  | .riscv64 => (rvAdd a b).1

def sub (p : Profile) (a b : Word) : Word :=
  match p with
  | .arm64 => Arm64.fpSub64 a b
  | .x86_64 => (X86.SoftFloat.faddsub X86.SoftFloat.binary64 0 true a b).1
  | .riscv64 => (rvSub a b).1

def mul (p : Profile) (a b : Word) : Word :=
  match p with
  | .arm64 => Arm64.fpMul64 a b
  | .x86_64 => (X86.SoftFloat.fmul X86.SoftFloat.binary64 0 a b).1
  | .riscv64 => (Decay.canonicalProduct a b).1

def square (p : Profile) (x : Word) := mul p x x
def weighted (p : Profile) (total value weight : Word) := add p total (mul p value weight)
end Binary64

open Binary64

def age (q : Request) (t : Topic) := q.now - t.graft
def quanta (q : Request) (t : Topic) :=
  age q t / (if t.quantum = 0 then 1 else t.quantum)

def timeInMesh (p : Profile) (q : Request) (t : Topic) :=
  weighted p 0 (minimum p (convert (quanta q t)) t.timeCap) t.timeWeight

/-- P1 and P3 apply only in the mesh. Activation and deficit are strict. -/
def mesh (p : Profile) (q : Request) (t : Topic) : Word :=
  if t.membership &&& 2 = 0 then 0 else
    let initial := timeInMesh p q t
    if t.activation < age q t ∧ less p t.deliveries t.threshold = true then
      weighted p initial (square p (sub p t.threshold t.deliveries)) t.meshWeight
    else initial

/-- Preserve the specified separate rounding and order P1, P3, P2, P3b, P4. -/
def contribution (p : Profile) (q : Request) (t : Topic) : Word :=
  let first := weighted p (mesh p q t) t.first t.firstWeight
  let failure := weighted p first t.failure t.failureWeight
  weighted p failure (square p t.invalid) t.invalidWeight

def topicStep (p : Profile) (q : Request) (i : Nat) (total : Word) :=
  let t := q.topic i
  if Params.active t.used t.flags q.scoring then
    weighted p total (contribution p q t) t.weight
  else total

def topics (p : Profile) (q : Request) (i : Nat) (total : Word) : Nat → Word
  | 0 => total
  | n+1 => topics p q (i+1) (topicStep p q i total) n

def application (p : Profile) (q : Request) (total : Word) :=
  weighted p (if less p 0 q.cap then minimum p total q.cap else total) q.app q.appWeight

def count (q : Request) := word (IpCount.reference q.address q.entries)

def colocation (p : Profile) (q : Request) (total : Word) :=
  if q.ipThreshold < count q then
    weighted p total (square p (convert (count q - q.ipThreshold))) q.ipWeight
  else total

def penalty (p : Profile) (q : Request) (total : Word) :=
  if less p q.behaviourThreshold q.behaviour then
    weighted p total (square p (sub p q.behaviour q.behaviourThreshold)) q.behaviourWeight
  else total

def reference (p : Profile) (q : Request) : Word × Word :=
  (0, if q.scoring = 0 then 0 else
    penalty p q (colocation p q (application p q (topics p q 0 0 q.topicCount))))

end Libp2p.PeerScore
