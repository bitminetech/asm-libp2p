import Reference.BackoffSecs

namespace Libp2p.BackoffSecs

def reciprocal : Nat := 0x20c49ba5e353f7cf
def reciprocalScale : Nat := 2 ^ 68

/-- The high half of an unsigned 128-bit product, followed by one more
shift, is equivalent to dividing the complete product by this scale. -/
def quotient (milliseconds : Nat) : Nat :=
  ((milliseconds / 8) * reciprocal) / reciprocalScale

def rounded (milliseconds : Nat) : Nat :=
  let q := quotient milliseconds
  q + if 1000 * q = milliseconds then 0 else 1

def highProduct (left right : BitVec 64) : BitVec 64 :=
  ((left.zeroExtend 128 * right.zeroExtend 128) >>> 64).setWidth 64

def quotientWord (milliseconds : BitVec 64) : BitVec 64 :=
  highProduct (milliseconds >>> 3) (BitVec.ofNat 64 reciprocal) >>> 4

def roundedWord (milliseconds : BitVec 64) : BitVec 64 :=
  let whole := quotientWord milliseconds
  whole + if whole * 1000#64 = milliseconds then 0#64 else 1#64

end Libp2p.BackoffSecs
