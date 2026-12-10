/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

import Init.Omega
import Init.RCases
import Init.WFTactics

namespace Nat

/-- Lean 4.36.0's square-and-multiply definition with Lean evaluation on 4.29.1. -/
@[expose, semireducible] public def powMod (b e m : @& Nat) : Nat :=
  if e = 0 then 1 % m
  else
    let r := powMod (b * b % m) (e / 2) m
    if e % 2 = 1 then r * b % m else r
termination_by e
decreasing_by omega

public theorem powMod_def (b e m : Nat) : powMod b e m = b ^ e % m := by
  fun_induction powMod b e m with
  | case1 b => rw [Nat.pow_zero]
  | case2 b e hne r hodd ih =>
    subst r
    have hod : 2 * (e / 2) + 1 = e := by omega
    rw [ih, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, Nat.mod_mul_mod,
      ← Nat.pow_succ, Nat.succ_eq_add_one, hod]
  | case3 b e hne r heven ih =>
    subst r
    have hev : 2 * (e / 2) = e := by omega
    rw [ih, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, hev]

end Nat
