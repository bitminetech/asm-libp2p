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

end Libp2p.Decay.X86_64
