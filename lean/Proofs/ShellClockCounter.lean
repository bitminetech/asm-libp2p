import Reference.ShellClock

namespace Libp2p.ShellClock

theorem counterSplit {c f : Word} (h : CounterRange c f) :
    (c / f) * 1000000 + ((c - c / f * f) * 1000000) / f = windowsUs c f := by
  have hf := h.positive
  have hd : c / f * f = word (c.toNat / f.toNat * f.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [word]
  have hl := Nat.div_mul_le_self c.toNat f.toNat
  have hs : (c - c / f * f).toNat = c.toNat % f.toNat := by
    rw [hd, BitVec.toNat_sub,BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hl c.isLt)]
    have hm := Nat.div_add_mod c.toNat f.toNat
    rw [Nat.mul_comm] at hm
    have bound := c.isLt
    omega
  have rm : c.toNat % f.toNat * 1000000 < 2^64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hf) (by decide)) h.fraction
  have split : c.toNat * 1000000 / f.toNat =
      c.toNat / f.toNat * 1000000 + c.toNat % f.toNat * 1000000 / f.toNat := by
    conv => lhs; arg 1; arg 1; rw [← Nat.div_add_mod c.toNat f.toNat]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_left _ _ hf, Nat.add_comm]
  apply BitVec.eq_of_toNat_eq
  simp only [windowsUs,word,BitVec.toNat_add,BitVec.toNat_udiv,BitVec.toNat_mul,hs,
    BitVec.toNat_ofNat,split]
  change ((_ % 2^64) + (c.toNat % f.toNat * 1000000 % 2^64) / f.toNat) % 2^64 = _
  rw [Nat.mod_eq_of_lt rm, Nat.mod_add_mod]
  rfl

end Libp2p.ShellClock
