module

public theorem dite_eq_left {c : Prop} [Decidable c] (hc : c)
    {α : Sort u} {t : c → α} {e : ¬ c → α} :
    dite c t e = t hc := dif_pos hc

public theorem dite_eq_right {c : Prop} [Decidable c] (hnc : ¬ c)
    {α : Sort u} {t : c → α} {e : ¬ c → α} :
    dite c t e = e hnc := dif_neg hnc
