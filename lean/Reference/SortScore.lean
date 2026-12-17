import Init.Data.BitVec
import Init.Data.List.Lemmas

namespace Libp2p.SortScore

abbrev Word := BitVec 64
abbrev Peer := BitVec 32
abbrev Scores := Peer → Word

/-- Binary64's low 63 bits order nonnegative magnitudes, including infinity.
    Both signed zeros have rank zero. NaNs are unordered. -/
def magnitude (x : Word) : Nat := x.toNat % 2^63
def ordered (x : Word) : Prop := magnitude x ≤ 0x7ff0000000000000
instance (x : Word) : Decidable (ordered x) := inferInstanceAs (Decidable (magnitude x ≤ (0x7ff0000000000000 : Nat)))
def rank (x : Word) : Int :=
  if x.toNat < 2^63 then Int.ofNat (magnitude x) else -Int.ofNat (magnitude x)

def stays (a b : Word) : Bool :=
  decide (ordered a ∧ ordered b ∧ rank b ≤ rank a)

/-- Hold the sorted prefix in reverse order. Stop at the first preceding
    score greater than or equal to the new score, preserving ties. -/
def insert (score : Scores) (x : Peer) : List Peer → List Peer
  | [] => [x]
  | y :: ys => if stays (score y) (score x) then x :: y :: ys
               else y :: insert score x ys

def sort (score : Scores) (xs : List Peer) : List Peer :=
  (xs.foldl (fun acc x => insert score x acc) []).reverse

end Libp2p.SortScore
