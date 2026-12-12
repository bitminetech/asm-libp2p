import Init.Data.UInt.Lemmas

namespace Libp2p.IdLess

def capacity : Nat := 48

/-- Established extents of the public peer-ID ranges. Bytes beyond these lengths
are reserved capacity and play no role in the ordering. -/
structure Input where
  left : List UInt8
  right : List UInt8
  leftFits : left.length ≤ capacity
  rightFits : right.length ≤ capacity

/-- The first unequal pair determines order using the unsigned byte values.
When one sequence ends, only a proper prefix sorts first. -/
def less : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then less xs ys else x.toNat < y.toNat

def Input.result (input : Input) : Nat := if less input.left input.right then 1 else 0

@[simp] theorem equal_is_false (xs : List UInt8) : less xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [less, ih]

theorem shared_prefix (common xs ys : List UInt8) :
    less (common ++ xs) (common ++ ys) = less xs ys := by
  induction common with
  | nil => rfl
  | cons x rest ih => simp [less, ih]

theorem differing_byte (common : List UInt8) (x y : UInt8) (xs ys : List UInt8)
    (different : x ≠ y) :
    less (common ++ x :: xs) (common ++ y :: ys) = decide (x.toNat < y.toNat) := by
  rw [shared_prefix]
  simp [less, different]

theorem proper_prefix (common : List UInt8) (x : UInt8) (xs : List UInt8) :
    less common (common ++ x :: xs) = true := by
  simpa using shared_prefix common [] (x :: xs)

theorem Input.result_range (input : Input) : input.result ≤ 1 := by
  unfold Input.result
  split <;> decide

end Libp2p.IdLess
