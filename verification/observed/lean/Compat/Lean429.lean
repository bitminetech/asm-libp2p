import Std

theorem ite_eq_left {c : Prop} [Decidable c] (hc : c)
    {α : Sort u} {t e : α} : (if c then t else e) = t := if_pos hc

theorem ite_eq_right {c : Prop} [Decidable c] (hnc : ¬c)
    {α : Sort u} {t e : α} : (if c then t else e) = e := if_neg hnc

theorem dite_eq_left {c : Prop} [Decidable c] (hc : c)
    {α : Sort u} {t : c → α} {e : ¬c → α} : dite c t e = t hc := dif_pos hc

theorem dite_eq_right {c : Prop} [Decidable c] (hnc : ¬c)
    {α : Sort u} {t : c → α} {e : ¬c → α} : dite c t e = e hnc := dif_neg hnc

-- The older simplifier leaves the two definitionally equal array instances.
macro_rules
  | `(tactic| simp [ByteArray.get!, getElem!_pos $xs $i $h]) =>
    `(tactic| simp only [ByteArray.get!, getElem!_pos $xs $i $h, List.getElem_toArray,
      Array.getElem_toList] <;> rfl)
