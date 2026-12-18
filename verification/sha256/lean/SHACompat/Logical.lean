import Lean

/- Pointwise list relation on aligned traces. This inductive has precisely
   the empty and simultaneous-cons cases, with no truncation. -/
inductive List.Forall₂ {α : Type u} {β : Type v} (r : α → β → Prop) :
    List α → List β → Prop where
  | nil : List.Forall₂ r [] []
  | cons {a b l₁ l₂} : r a b → List.Forall₂ r l₁ l₂ → List.Forall₂ r (a :: l₁) (b :: l₂)

theorem if_congr {p q : Prop} [Decidable p] [Decidable q] {α : Sort u} {a b c d : α}
    (pq : p ↔ q) (ac : a = c) (bd : b = d) :
    (if p then a else b) = (if q then c else d) := by
  cases propext pq
  cases ac
  cases bd
  split <;> simp_all

macro "tauto" : tactic => `(tactic| grind only)
