import Requirements.SortScore

namespace Libp2p.SortScore

inductive Phase where
  | outer (i : Nat)
  | inner (i j : Nat) (x : Peer)
  | place (i j : Nat) (x : Peer)

inductive Tag where
  | pick (i : Nat) (x : Peer)
  | first
  | keep (j : Nat) (y : Peer)
  | shift (j : Nat) (y : Peer)
  | put (j : Nat)

inductive Step (q : Request) : Phase → List Peer → Tag → Phase → List Peer → Prop
  | pick {i x} {xs : List Peer} (fit : i < q.input.length) (found : xs[i]? = some x)
      (member : x ∈ q.input) :
      Step q (.outer i) xs (.pick i x) (.inner i i x) xs
  | first {i x} {xs : List Peer} :
      Step q (.inner i 0 x) xs .first (.place i 0 x) xs
  | keep {i j x y} {xs : List Peer} (fit : j+1 < q.input.length) (found : xs[j]? = some y)
      (member : y ∈ q.input) (cmp : stays (q.score y) (q.score x) = true) :
      Step q (.inner i (j+1) x) xs (.keep j y) (.place i (j+1) x) xs
  | shift {i j x y} {xs : List Peer} (fit : j+1 < q.input.length) (found : xs[j]? = some y)
      (member : y ∈ q.input) (cmp : ¬stays (q.score y) (q.score x) = true) :
      Step q (.inner i (j+1) x) xs (.shift j y) (.inner i j x) (xs.set (j+1) y)
  | put {i j x xs} (fit : j < q.input.length) (next : i < q.input.length) :
      Step q (.place i j x) xs (.put j) (.outer (i+1)) (xs.set j x)

inductive Plan (q : Request) : Phase → List Peer → List Tag → Prop
  | done {i xs} (stop : q.input.length ≤ i) (bound : i ≤ 65536) (spec : Spec q xs) :
      Plan q (.outer i) xs []
  | next {a xs tag b ys tags} (step : Step q a xs tag b ys) (rest : Plan q b ys tags) :
      Plan q a xs (tag :: tags)

def Schedule (q : Request) (tags : List Tag) :=
  Plan q (.outer 1) q.input tags ∧ tags.length ≤ q.input.length * (q.input.length+3)

end Libp2p.SortScore
