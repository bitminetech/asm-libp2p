import Proofs.IdxFindReference

namespace Libp2p.IdxFind

theorem comparison_bound {α : Type} (probe : List α) (pair : Word → Word → List α)
    (next : List α) (width : Nat)
    (cost : ∀ l r, probe.length + (pair l r).length + next.length ≤ width)
    (l r : Word) (xs ys : Bytes) :
    (comparePath probe pair next l r xs ys).length ≤ width * xs.length + probe.length := by
  induction xs generalizing l r ys with
  | nil => simp [comparePath]
  | cons x xs ih =>
    cases ys with
    | nil => simp [comparePath]
    | cons y ys =>
      have h := ih (l+1) (r+1) ys
      have c := cost l r
      rw [comparePath, List.length_cons, Nat.mul_succ]
      split <;> simp only [List.length_append,List.length_nil] <;> omega

theorem scan_bound {α : Type} (needle : Bytes) (data : Word) (empty : List α)
    (test : Nat → List α) (init probe : List α) (pair : Word → Word → List α)
    (next advance : List α) (width overhead : Nat)
    (inner : ∀ l r, probe.length + (pair l r).length + next.length ≤ width)
    (outer : ∀ p, (test p).length + init.length + probe.length + advance.length ≤ overhead)
    (atRow : Nat → Word) (p : Nat) (rows : List Bytes) :
    (scan needle data empty test init probe pair next advance atRow p rows).length ≤
      (width * needle.length + overhead) * rows.length + empty.length := by
  induction rows generalizing p with
  | nil => simp [scan]
  | cons e tail ih =>
    have h := ih (p+1)
    have more := comparison_bound probe pair next width inner data (atRow p+8) needle e
    have cost := outer p
    rw [scan,List.length_cons,Nat.mul_succ]
    split <;> split <;> simp only [List.length_append,List.length_nil] <;> omega

end Libp2p.IdxFind
