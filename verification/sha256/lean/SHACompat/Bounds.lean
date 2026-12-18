import Init

theorem Eq.le {m n : Nat} (h : m = n) : m ≤ n := Nat.le_of_eq h

theorem Nat.le.trans {a b c : Nat} (h : a ≤ b) (k : b ≤ c) : a ≤ c := Nat.le_trans h k
