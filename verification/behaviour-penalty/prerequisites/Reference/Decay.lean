import Init.Data.BitVec
import Init.Data.Nat.Bitwise

namespace Libp2p.Decay

abbrev Word := BitVec 64

def sign (x : Word) : Bool := x.getLsbD 63
def exponent (x : Word) : Nat := (x.toNat / 2^52) % 2048
def fraction (x : Word) : Nat := x.toNat % 2^52
def magnitude (x : Word) : Nat := x.toNat % 2^63

def isNaN (x : Word) : Bool := exponent x == 2047 && fraction x != 0
def signalingNaN (x : Word) : Bool := isNaN x && fraction x < 2^51
def isInfinity (x : Word) : Bool := exponent x == 2047 && fraction x == 0
def isZero (x : Word) : Bool := magnitude x == 0

def significand (x : Word) : Nat :=
  if exponent x = 0 then fraction x else 2^52 + fraction x

/-- A finite operand represents its signed significand times this power of two. -/
def power (x : Word) : Int := Int.ofNat (max 1 (exponent x)) - 1075

def encode (negative : Bool) (exponent fraction : Nat) : Word :=
  BitVec.ofNat 64 ((if negative then 2^63 else 0) + exponent * 2^52 + fraction)

structure Flags where
  invalid : Bool := false
  overflow : Bool := false
  underflow : Bool := false
  inexact : Bool := false
  deriving DecidableEq, Repr

/-- Round the product coefficient at a fixed power of two, with ties to even. -/
def round (coefficient : Nat) (shift : Int) : Nat × Bool :=
  if shift ≤ 0 then (coefficient * 2^(-shift).toNat, false)
  else
    let divisor := 2^shift.toNat
    let whole := coefficient / divisor
    let rest := coefficient % divisor
    let increment := divisor < 2 * rest || (divisor == 2 * rest && whole % 2 == 1)
    (whole + if increment then 1 else 0, rest != 0)

/-- Round a signed exact dyadic value to binary64. The minimum output quantum
    is 2⁻¹⁰⁷⁴. Tininess for RV64D exceptions is detected after rounding. -/
def roundProduct (negative : Bool) (coefficient : Nat) (inputPower : Int) : Word × Flags :=
  if coefficient = 0 then (encode negative 0 0, {})
  else
    let top := inputPower + Int.ofNat coefficient.log2
    let quantum := max (-1074) (top - 52)
    let rounded := (round coefficient (quantum - inputPower)).1
    let inexact := (round coefficient (quantum - inputPower)).2
    if quantum = -1074 ∧ rounded < 2^52 then
      (encode negative 0 rounded, { underflow := inexact, inexact })
    else
      let carry := 2^53 ≤ rounded
      let exponent := quantum + if carry then 1076 else 1075
      if exponent ≥ 2047 then (encode negative 2047 0, { overflow := true, inexact := true })
      else
        let unbounded := round coefficient (top - 52 - inputPower)
        let tiny := top = -1023 ∧ unbounded.1 < 2^53
        (encode negative exponent.toNat ((if carry then rounded / 2 else rounded) - 2^52),
          { underflow := inexact && decide tiny, inexact })

def finiteProduct (a b : Word) : Word × Flags :=
  roundProduct (sign a != sign b) (significand a * significand b) (power a + power b)

def canonicalNaN : Word := 0x7ff8000000000000

/-- A canonical-NaN RNE profile, used by RV64D. Finite products use the same rounding
    on all three ISAs, while the other two architectures retain their own NaN selection. -/
def canonicalProduct (a b : Word) : Word × Flags :=
  if isNaN a || isNaN b then (canonicalNaN, { invalid := signalingNaN a || signalingNaN b })
  else if (isInfinity a && isZero b) || (isZero a && isInfinity b) then
    (canonicalNaN, { invalid := true })
  else if isInfinity a || isInfinity b then (encode (sign a != sign b) 2047 0, {})
  else finiteProduct a b

/-- ARM64 chooses the first signaling NaN in operand order, then the first
    quiet NaN. Invalid multiplication without a NaN operand uses a default NaN. -/
def armProduct (a b : Word) : Word :=
  if signalingNaN a then a ||| 0x0008000000000000
  else if signalingNaN b then b ||| 0x0008000000000000
  else if isNaN a then a
  else if isNaN b then b
  else (canonicalProduct a b).1

/-- x86-64 takes the first NaN in operand order and quiets it. Invalid
    multiplication without an input NaN returns the negative indefinite. -/
def x86Product (a b : Word) : Word :=
  if isNaN a then a ||| 0x0008000000000000
  else if isNaN b then b ||| 0x0008000000000000
  else if (isInfinity a && isZero b) || (isZero a && isInfinity b) then 0xfff8000000000000
  else (canonicalProduct a b).1

/-- Compare the absolute product to the signed threshold. Equality or an
    unordered comparison retains the original product, including its sign. -/
def below (product threshold : Word) : Bool :=
  !isNaN product && !isNaN threshold && !sign threshold && magnitude product < magnitude threshold

def update (product threshold : Word) : Word :=
  if below product threshold then 0 else product

def canonical (counter factor threshold : Word) : Word × Flags :=
  let (product, flags) := canonicalProduct counter factor
  (update product threshold, { flags with invalid := flags.invalid || isNaN product || isNaN threshold })

end Libp2p.Decay
