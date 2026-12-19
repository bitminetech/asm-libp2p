import Reference.Params
import Reference.Decay
import Reference.BehaviourPenalty
import Arm64.Trusted.ISA.Float
import X86.SoftFloat

namespace Libp2p.ScoreMeshLeave

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Profile := BehaviourPenalty.Profile

/-- Only the declared public fields are inspected. -/
structure Request where
  scoring : Word
  used : Word
  flags : Word
  member : Word
  now : Word
  graft : Word
  activation : Word
  deliveries : Word
  threshold : Word
  failure : Word

def enabled (q : Request) := q.scoring ≠ 0
def occupied (q : Request) := q.used ≠ 0
def configured (q : Request) := q.flags &&& 2 ≠ 0
def joined (q : Request) := q.member &&& 2 ≠ 0
def mature (q : Request) := q.activation < q.now - q.graft

instance (q : Request) : Decidable (enabled q) := by unfold enabled; infer_instance
instance (q : Request) : Decidable (occupied q) := by unfold occupied; infer_instance
instance (q : Request) : Decidable (configured q) := by unfold configured; infer_instance
instance (q : Request) : Decidable (joined q) := by unfold joined; infer_instance
instance (q : Request) : Decidable (mature q) := by unfold mature; infer_instance

def eligible (q : Request) := Params.active q.used q.flags q.scoring ∧ joined q ∧ mature q
instance (q : Request) : Decidable (eligible q) := by unfold eligible Params.active; infer_instance

namespace Binary64
open BehaviourPenalty (Exceptions isNaN isSignaling isInfinity sign signedUnits roundUnits)

/-- RNE addition in units of the least subnormal. The sign of an exact
    cancellation is positive unless both addends are negative zero. -/
def rvAdd (a b : Word) : Word × Exceptions :=
  if isNaN a || isNaN b then
    (Decay.canonicalNaN, { invalid := isSignaling a || isSignaling b })
  else if isInfinity a && isInfinity b && sign a != sign b then
    (Decay.canonicalNaN, { invalid := true })
  else if isInfinity a then (a, {})
  else if isInfinity b then (b, {})
  else
    let sum := signedUnits a + signedUnits b
    roundUnits (decide (sum < 0) || (sum == 0 && sign a && sign b)) sum.natAbs

def rvSub (a b : Word) := rvAdd a (b ^^^ 0x8000000000000000)
def rvLess (a b : Word) : Bool :=
  !isNaN a && !isNaN b && !(Decay.isZero a && Decay.isZero b) &&
    (if sign a != sign b then sign a else if sign a then b < a else a < b)

def less (p : Profile) (a b : Word) : Bool :=
  match p with
  | .arm64 => (Arm64.fpCmp Arm64.fpFormat64 false a b).1.n
  | .x86_64 => match X86.SoftFloat.fcmp X86.SoftFloat.binary64 b a with
    | .gt => true
    | _ => false
  | .riscv64 => rvLess a b

/-- Each arithmetic operation rounds separately. Use the pinned pure
    binary64 operators for the two profiles with payload-preserving NaNs. -/
def penalty (p : Profile) (threshold deliveries failure : Word) : Word :=
  match p with
  | .arm64 =>
    let deficit := Arm64.fpSub64 threshold deliveries
    Arm64.fpAdd64 (Arm64.fpMul64 deficit deficit) failure
  | .x86_64 =>
    let d := (X86.SoftFloat.faddsub X86.SoftFloat.binary64 0 true threshold deliveries).1
    let square := (X86.SoftFloat.fmul X86.SoftFloat.binary64 0 d d).1
    (X86.SoftFloat.faddsub X86.SoftFloat.binary64 0 false square failure).1
  | .riscv64 =>
    let d := (rvSub threshold deliveries).1
    (rvAdd (Decay.canonicalProduct d d).1 failure).1
end Binary64

def charge (p : Profile) (q : Request) :=
  eligible q ∧ Binary64.less p q.deliveries q.threshold = true
instance (p : Profile) (q : Request) : Decidable (charge p q) := by unfold charge; infer_instance

def updated (p : Profile) (q : Request) :=
  Binary64.penalty p q.threshold q.deliveries q.failure

def reference (p : Profile) (q : Request) : Word × Word :=
  (0, if charge p q then updated p q else q.failure)

def applyUpdate {M : Type} (p : Profile) (q : Request) (write : M → Word → Word → M)
    (cell : Word) (m : M) : M :=
  if charge p q then write m (cell+40) (reference p q).2 else m

end Libp2p.ScoreMeshLeave
