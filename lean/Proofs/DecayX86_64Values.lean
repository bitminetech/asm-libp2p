import Proofs.DecayX86_64Steps

namespace Libp2p.Decay.X86_64

open X86 X86.SoftFloat

def low (s : Cpu) (reg : XmmReg) : Word := (s.getXmm reg).setWidth 64

private theorem low_roundtrip (x : Word) : (x.setWidth 128).setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have bound := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat < 2^128 by omega), Nat.mod_eq_of_lt bound]

theorem low_set (s : Cpu) (r : XmmReg) (x : Word) :
    low (s.setXmm r (x.setWidth 128)) r = x := by
  unfold low
  rw [Cpu.getXmm_setXmm_same]
  exact low_roundtrip x

private theorem lowered (d : BitVec 128) (x : Word) :
    ((((d >>> (64 : Nat)) <<< (64 : Nat)) ||| x.setWidth 128).setWidth 64) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp [inside]

private theorem low_mulLane (s : Cpu) (p : Word × BitVec 32) :
    low (mulResult s p) .x1 = p.1 := by
  change (({s with mxcsr := s.mxcsr ||| p.2}.setXmm .x1 _).getXmm .x1).setWidth 64 = _
  rw [Cpu.getXmm_setXmm_same]
  simpa only [BitVec.setWidth_eq] using lowered (s.getXmm .x1) p.1

private theorem packed_product (d : BitVec 128) (p : Word × BitVec 32) :
    (let (r, fl) := p; ((((d >>> (64 : Nat)) <<< (64 : Nat)) |||
      (r.setWidth 64).setWidth 128), fl)) =
    ((((d >>> (64 : Nat)) <<< (64 : Nat)) ||| (p.1.setWidth 64).setWidth 128), p.2) := by
  cases p
  rfl

private theorem varith_product (d : BitVec 128) (a : Word) (rc : Nat) :
    varithLow .mul .q rc d a =
    ((((d >>> (64 : Nat)) <<< (64 : Nat)) |||
      ((fmul binary64 rc (d.setWidth 64) a).1.setWidth 64).setWidth 128),
      (fmul binary64 rc (d.setWidth 64) a).2) :=
  packed_product d (fmul binary64 rc (d.setWidth 64) a)

private theorem mul_repack (s : Cpu) : mulEffect s =
    mulResult s (fmul binary64 (mxcsrRC s.mxcsr) (low s .x1) (low s .x0)) := by
  unfold mulEffect
  rw [varith_product]
  rfl

set_option maxRecDepth 30000 in
theorem multiplication (s : Cpu) (rounding : mxcsrRC s.mxcsr = 0) :
    low (mulEffect s) .x1 = x86Product (low s .x1) (low s .x0) ∧
    (mulEffect s).mxcsr = s.mxcsr ||| (fmul binary64 0 (low s .x1) (low s .x0)).2 := by
  rw [mul_repack, rounding]
  constructor
  · calc
      _ = (fmul binary64 0 (low s .x1) (low s .x0)).1 :=
        low_mulLane s (fmul binary64 0 (low s .x1) (low s .x0))
      _ = _ := mul_value _ _
  · rfl

theorem compare_flags (s : Cpu) (p t : Word)
    (left : low s .x2 = t) (right : low s .x3 = binary64.mag p) :
    ((compareEffect s).flags.cf || (compareEffect s).flags.zf) = !below p t := by
  change ((Flags.fcmpFlags (fcmp binary64 (low s .x2) (low s .x3)) s.flags).cf ||
      (Flags.fcmpFlags (fcmp binary64 (low s .x2) (low s .x3)) s.flags).zf) = _
  rw [left, right, ← compare_below]
  generalize fcmp binary64 t (binary64.mag p) = cmp
  cases cmp <;> rfl

theorem binary64_unsigned (p : Word) :
    binary64.mag p = p &&& 0x7fffffffffffffff := rfl

private abbrev stickyOnly (flags : BitVec 32) : Prop := flags &&& 0xffc0 = 0

private theorem sticky_union {a b : BitVec 32} (ha : stickyOnly a) (hb : stickyOnly b) :
    stickyOnly (a ||| b) := by
  unfold stickyOnly at *
  rw [BitVec.and_or_distrib_right, ha, hb]
  rfl

private theorem sticky_round_choices (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    stickyOnly (if p then (if q then 0 else if r then 0x30 else 0x20) else 0x28) := by
  unfold stickyOnly
  split
  · split
    · decide
    · split <;> decide
  · decide

private theorem round_flags_sticky (f : Fmt) (rc : Nat) (neg : Bool) (m : Nat) (e : Int) :
    stickyOnly (roundPack f rc neg m e).2 := by
  unfold roundPack
  change stickyOnly ((if _ then ((_ : Word), if _ then 0 else if _ then 0x30 else 0x20)
    else ((_ : Word), 0x28)).2)
  rw [apply_ite (fun p : Word × BitVec 32 => p.2)]
  exact sticky_round_choices _ _ _

private theorem product_flags_sticky (f : Fmt) (rc : Nat) (a b : Word) :
    stickyOnly (fmul f rc a b).2 := by
  have snan : stickyOnly (if f.isSNaN a || f.isSNaN b then fIE else 0) := by
    split <;> rfl
  have de : stickyOnly (if f.isDenormal a || f.isDenormal b then fDE else 0) := by
    split <;> rfl
  unfold fmul
  dsimp only
  split
  · exact snan
  · split
    · exact snan
    · split
      · split
        · change stickyOnly fIE
          unfold stickyOnly
          decide
        · exact de
      · split
        · exact de
        · generalize sig f a = sa
          generalize sig f b = sb
          cases sa
          cases sb
          exact sticky_union (round_flags_sticky _ _ _ _ _) de

theorem mul_environment (s : Cpu) (h : fpEnvironment s) : fpEnvironment (mulEffect s) := by
  unfold fpEnvironment at *
  rw [mul_repack]
  change (s.mxcsr ||| (fmul binary64 (mxcsrRC s.mxcsr) (low s .x1) (low s .x0)).2) &&& 0xffc0 = _
  rw [BitVec.and_or_distrib_right, h]
  have flags := product_flags_sticky binary64 (mxcsrRC s.mxcsr) (low s .x1) (low s .x0)
  unfold stickyOnly at flags
  rw [flags]
  rfl

end Libp2p.Decay.X86_64
