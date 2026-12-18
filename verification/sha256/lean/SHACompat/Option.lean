import Lean

attribute [refl] Nat.le_refl

/- Expose guard reduction and pointwise simplification under an Option bind. -/
@[simp] theorem sha_guard_true : (guard True : Option Unit) = some () := rfl
@[simp] theorem sha_guard_false : (guard False : Option Unit) = none := rfl

@[congr] theorem sha_congr_bind {α β : Type} {a b : Option α} {f g : α → Option β}
    (h : a = b) (k : ∀ v, b = some v → f v = g v) : a.bind f = b.bind g := by
  cases h
  exact Option.bind_congr k
