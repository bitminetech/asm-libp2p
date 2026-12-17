import Reference.SortScore
import Reference.PeerAt

namespace Libp2p.SortScore

abbrev word := BitVec.ofNat 64
def cell (p : Word) (i : Nat) := p + word (4*i)
def field (table : Word) (x : Peer) := table + word (x.toNat * PeerAt.peerStride + 160)

structure Request where
  input : List Peer
  score : Scores
  slots : Nat

structure Valid (q : Request) : Prop where
  capacity : q.input.length ≤ 65536
  bounded : q.slots ≤ 65536
  indexes : ∀ x ∈ q.input, x.toNat < q.slots

def Contents (load : Word → Peer) (p : Word) (xs : List Peer) : Prop :=
  ∀ i x, xs[i]? = some x → load (cell p i) = x

def Numeric (f : Scores) (xs : List Peer) := ∀ x ∈ xs, ordered (f x)

def Ties (f : Scores) (xs ys : List Peer) := ∀ k : Int,
  ys.filter (fun x => decide (ordered (f x) ∧ rank (f x) = k)) =
  xs.filter (fun x => decide (ordered (f x) ∧ rank (f x) = k))

def Spec (q : Request) (ys : List Peer) :=
  ys = sort q.score q.input ∧ ys.Perm q.input ∧ Ties q.score q.input ys ∧
  (Numeric q.score q.input → ys.Pairwise (fun a b => rank (q.score b) ≤ rank (q.score a)))

/-- The two out-of-range comparison keys implement the unordered case. -/
def key (bad x : Word) : Word :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then bad else x + 0x8000000000000000
  else if 0xfff0000000000000 < x then bad else 0 - x

end Libp2p.SortScore
