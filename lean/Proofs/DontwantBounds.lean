import Proofs.DontwantReference

namespace Libp2p.Dontwant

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

theorem scan_bound {α : Type} (q : Request) (data : Word) (empty : List α)
    (test age : Nat → List α) (init probe : List α) (pair : Word → Word → List α)
    (next advance hit : List α) (width overhead : Nat)
    (inner : ∀ l r, probe.length + (pair l r).length + next.length ≤ width)
    (outer : ∀ p, (test p).length + (age p).length + init.length + probe.length + advance.length + hit.length ≤ overhead)
    (atRow : Nat → Word) (p : Nat) (rows : List Entry) :
    (scan q data empty test age init probe pair next advance hit atRow p rows).length ≤
      (width * q.count + overhead) * rows.length + empty.length := by
  induction rows generalizing p with
  | nil => simp [scan]
  | cons e tail ih =>
    have h := ih (p+1)
    have more := comparison_bound probe pair next width inner data (atRow p+16) (name q) e.name
    rw [name_length] at more
    have cost := outer p
    rw [scan,List.length_cons,Nat.mul_succ]
    split <;> split <;> (try split) <;> simp only [List.length_append,List.length_nil] <;> omega

end Libp2p.Dontwant
