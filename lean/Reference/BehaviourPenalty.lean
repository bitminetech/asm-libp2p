import Init.Data.BitVec
import Init.Data.Nat.Bitwise

namespace Libp2p.BehaviourPenalty

abbrev Word := BitVec 64

def sign (x : Word) : Bool := x.getLsbD 63
def exponent (x : Word) : Nat := (x.toNat / 2^52) % 2048
def fraction (x : Word) : Nat := x.toNat % 2^52
def isNaN (x : Word) : Bool := exponent x == 2047 && fraction x != 0
def isSignaling (x : Word) : Bool := isNaN x && fraction x < 2^51
def isInfinity (x : Word) : Bool := exponent x == 2047 && fraction x == 0
def isSubnormal (x : Word) : Bool := exponent x == 0 && fraction x != 0

def encode (negative : Bool) (exponent fraction : Nat) : Word :=
  BitVec.ofNat 64 ((if negative then 2^63 else 0) + exponent * 2^52 + fraction)

structure Exceptions where
  invalid : Bool := false
  overflow : Bool := false
  underflow : Bool := false
  inexact : Bool := false
  denormalOperand : Bool := false
  deriving DecidableEq, Repr

/-- Exact magnitude of a finite binary64, in units of the least subnormal. -/
def units (x : Word) : Nat :=
  (if exponent x = 0 then fraction x else 2^52 + fraction x) * 2^(exponent x - 1)

def signedUnits (x : Word) : Int :=
  if sign x then -(Int.ofNat (units x)) else Int.ofNat (units x)

/-- Divide by a power of two, rounding to nearest with even ties. -/
def nearest (n shift : Nat) : Nat × Bool :=
  let d := 2^shift
  let q := n / d
  let r := n % d
  (q + if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then 1 else 0, r != 0)

/-- Rounding an exact integer multiple of 2^-1074 can never round a
    nonzero tiny value inexactly. This is the geometry of binary64 addition. -/
def roundUnits (negative : Bool) (n : Nat) : Word × Exceptions :=
  if n < 2^52 then (encode negative 0 n, {})
  else
    let shift := n.log2 - 52
    let (sig, inexact) := nearest n shift
    let carry := sig = 2^53
    let e := shift + if carry then 2 else 1
    if e ≥ 2047 then (encode negative 2047 0, {overflow := true, inexact := true})
    else (encode negative e ((if carry then sig / 2 else sig) - 2^52), {inexact})

def roundedCount (count : Word) : Word × Exceptions :=
  roundUnits false (count.toNat * 2^1074)

inductive Profile
  | arm64 | x86_64 | riscv64
  deriving DecidableEq

def addCount (profile : Profile) (counter increment : Word) : Word × Exceptions :=
  if isNaN counter then
    (if profile = .riscv64 then 0x7ff8000000000000 else counter ||| 0x0008000000000000,
      {invalid := isSignaling counter})
  else if isInfinity counter then (counter, {})
  else
    let exact := signedUnits counter + Int.ofNat (units increment)
    roundUnits (exact < 0) exact.natAbs

def update (profile : Profile) (counter count : Word) : Word × Exceptions :=
  let conversion := roundedCount count
  let addition := addCount profile counter conversion.1
  (addition.1, { addition.2 with
    inexact := addition.2.inexact || conversion.2.inexact
    denormalOperand := profile == .x86_64 && isSubnormal counter })

theorem nearest_zero (n : Nat) : nearest n 0 = (n, false) := by
  simp [nearest, Nat.mod_one]

theorem roundUnits_exact_subnormal {n : Nat} (tiny : n < 2^52) (negative : Bool) :
    roundUnits negative n = (encode negative 0 n, {}) := by
  simp only [roundUnits, if_pos tiny]

theorem no_underflow (negative : Bool) (n : Nat) :
    (roundUnits negative n).2.underflow = false := by
  unfold roundUnits
  split
  · rfl
  · dsimp
    split <;> split <;> rfl

theorem addition_no_underflow (profile : Profile) (counter increment : Word) :
    (addCount profile counter increment).2.underflow = false := by
  unfold addCount
  split
  · rfl
  · split
    · rfl
    · exact no_underflow _ _

theorem update_no_underflow (profile : Profile) (counter count : Word) :
    (update profile counter count).2.underflow = false :=
  addition_no_underflow profile counter (roundedCount count).1

end Libp2p.BehaviourPenalty
