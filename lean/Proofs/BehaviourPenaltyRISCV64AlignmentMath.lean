import Proofs.BehaviourPenaltyRISCV64Jam

namespace Libp2p.BehaviourPenalty.RISCV64

theorem align_reference (negative subtract : Bool) (hi lo major minor : Nat)
    (expOrd : lo ≤ hi) (pos : 0 < lo) (loHi : 4 ≤ hi)
    (majorBound : 2^52 ≤ major) (minorBound : minor < 2^53) :
    roundUnits negative (magnitude subtract (major * 2^(hi-1)) (minor * 2^(lo-1))) =
      roundUnits negative (magnitude subtract (major*8) (stickyRight (minor*8) (hi-lo)) * 2^(hi-4)) := by
  by_cases narrow : hi - lo ≤ 3
  · have h := rounded_aligned_near negative subtract major minor (hi-lo) (hi-1) narrow (by omega)
    rw [show hi-1-(hi-lo) = lo-1 by omega, show hi-1-3 = hi-4 by omega] at h
    exact h
  · have k : hi-lo-4+4 = hi-lo := by omega
    have u : lo-1+(hi-lo-4)+4 = hi-1 := by omega
    have s : lo-1+(hi-lo-4)+1 = hi-4 := by omega
    simpa only [k, u, s] using
      rounded_aligned_far negative subtract major minor (hi-lo-4) (lo-1) majorBound minorBound

theorem sticky_padded_le (minor dist : Nat) :
    stickyRight (minor*8) dist ≤ minor*8 := by
  unfold stickyRight
  dsimp only
  split
  · exact Nat.div_le_self _ _
  · have pos : 0 < minor * 8 % 2^dist := by omega
    rw [sticky_bit]
    have tail := Nat.mod_add_div (minor*8) (2^dist)
    have m := Nat.mul_le_mul_right ((minor*8) / 2^dist) (Nat.succ_le_of_lt (Nat.two_pow_pos dist))
    omega

theorem sticky_padded_small (minor dist : Nat) (h : minor < 2^53) (away : 0 < dist) :
    stickyRight (minor*8) dist < 2^55 := by
  have floor : (minor*8) / 2^dist ≤ (minor*8) / 2 := by
    apply Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) away)
    decide
  unfold stickyRight
  dsimp only
  split
  · omega
  · rw [sticky_bit]
    omega

theorem scales_order (major minor hi lo : Nat)
    (ord : lo ≤ hi) (positive : 0 < lo) (wide : 2^52 ≤ major) (small : minor < 2^53)
    (same : hi = lo → minor ≤ major) :
    minor * 2^(lo-1) ≤ major * 2^(hi-1) := by
  by_cases eq : hi = lo
  · rw [eq]
    exact Nat.mul_le_mul_right _ (same eq)
  · have p : lo-1+1 ≤ hi-1 := by omega
    have factor : 2^(lo-1) * 2 ≤ 2^(hi-1) := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) p
    have h : minor ≤ major * 2 := by omega
    calc
      minor * 2^(lo-1) ≤ (major*2) * 2^(lo-1) := Nat.mul_le_mul_right _ h
      _ = major * (2^(lo-1) * 2) := by rw [Nat.mul_assoc, Nat.mul_comm 2]
      _ ≤ major * 2^(hi-1) := Nat.mul_le_mul_left _ factor

theorem sign_subtract (a b : Nat) (negative : Bool) :
    (if negative then -(Int.ofNat a) else Int.ofNat a) + Int.ofNat b =
      if negative then
        if b ≤ a then -(Int.ofNat (a-b)) else Int.ofNat (b-a)
      else Int.ofNat (a+b) := by
  cases negative
  · rfl
  · simp only [if_true]
    split
    · rename_i h
      change - (a : Int) + (b : Int) = - ((a-b : Nat) : Int)
      rw [Int.ofNat_sub h]
      omega
    · rename_i h
      change - (a : Int) + (b : Int) = ((b-a : Nat) : Int)
      rw [Int.ofNat_sub (by omega : a ≤ b)]
      omega

theorem normalize_guard (n : Nat) (nz : n ≠ 0) (small : n < 2^56) :
    let d := 55-n.log2
    2^55 ≤ n*2^d ∧ n*2^d < 2^56 ∧ d ≤ 55 := by
  dsimp only
  have high := (Nat.log2_lt nz).2 small
  have log := log2_scale nz (55-n.log2)
  have pos := Nat.mul_ne_zero nz (Nat.ne_of_gt (Nat.two_pow_pos (55-n.log2)))
  refine ⟨(Nat.le_log2 pos).1 (by omega), (Nat.log2_lt pos).1 (by omega), Nat.sub_le _ _⟩

theorem normalize_units (n d scale : Nat) (fits : d ≤ scale) :
    n*2^d * 2^(scale-d) = n * 2^scale := by
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le fits]

end Libp2p.BehaviourPenalty.RISCV64
