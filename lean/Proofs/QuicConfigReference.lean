import Requirements.QuicConfig

namespace Libp2p.QuicConfig

theorem outcome {q : Request} (v : Valid q) : Outcome q := by
  refine ⟨rfl,rfl,?_,?_,rfl,?_⟩
  · intro i h
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  · have h := v.2
    simp only [field,BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by change (q 768).toNat + 16384 < 2^64;omega)]
    rfl
  intro i lo hi
  have : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl

end Libp2p.QuicConfig
