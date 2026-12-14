import Proofs.BehaviourPenaltyRISCV64CountRound

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

private theorem countTrace_before (n stop : Nat) (h : 100 ≤ stop) : stop ∉ countTrace n := by
  induction n with
  | zero => simp [countTrace]; omega
  | succ n ih => simp [countTrace, ih]; omega

theorem count_path (s : ScalarState) (cnt : Word) (nz : cnt.toNat ≠ 0)
    (arg : s.read (.Regidx 11) = cnt) (preset : s.read (.Regidx 16) = 1086) :
    let ref := roundedCount cnt
    let exp := exponent ref.1
    ∃ fuel out path, fuel ≤ 266 ∧ runUntil 130 fuel 74 s = some (path, out) ∧ 332 ∉ path ∧
      1023 ≤ exp ∧ exp ≤ 1087 ∧
      (out.read (.Regidx 16)).toNat = exp ∧
      (out.read (.Regidx 17)).toNat = 2^52 + fraction ref.1 ∧
      out.read (.Regidx 12) = s.read (.Regidx 12) ||| (if ref.2.inexact then 1#64 else 0) ∧
      out.read (.Regidx 13) = s.read (.Regidx 13) ∧
      out.read (.Regidx 14) = s.read (.Regidx 14) ∧
      out.read (.Regidx 15) = s.read (.Regidx 15) ∧
      out.read (.Regidx 31) = s.read (.Regidx 31) := by
  dsimp only
  have h := count_normalize s (by rwa [arg]) 0
  rw [arg] at h
  dsimp only at h
  obtain ⟨normalized, normPath, normValue, normExp, frame, _⟩ := h
  let n := 63-cnt.toNat.log2
  have nbound : n ≤ 63 := Nat.sub_le _ _
  have log := (Nat.log2_lt nz).2 cnt.isLt
  have normExpNat : (normalized.read (.Regidx 16)).toNat = 1023+cnt.toNat.log2 := by
    rw [normExp, preset, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 n).toNat ≤ 1086; rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
    change 1086 - n % (2^64) = _
    dsimp only [n]
    omega
  obtain ⟨el, eu, ep, sig, flag⟩ := count_fields cnt nz normalized normValue normExpNat
  obtain ⟨out, next, op, oe, ofl, c13, c14, c15, c31⟩ := count_round_path normalized 0
  have normSafe := countTrace_before n 332 (by decide)
  have all := runUntil_compose normPath next (countTrace_before n 130 (by decide))
  refine ⟨_, out, _, ?_, all, ?_, el, eu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [n] at nbound; omega
  · rw [List.mem_append]
    intro h
    rcases h with h | h
    · exact normSafe h
    · rw [List.mem_append] at h
      rcases h with h | h
      · contradiction
      · split at h <;> contradiction
  · exact (congrArg BitVec.toNat oe).trans ep
  · exact (congrArg BitVec.toNat op).trans sig
  · let bit : Word := if (roundedCount cnt).2.inexact then 1 else 0
    have fr := frame (.Regidx 12) (by intro h; cases h) (by intro h; cases h)
    exact ofl.trans (flag.trans (congrArg (· ||| bit) fr))
  · exact c13.trans (frame _ (by intro h; cases h) (by intro h; cases h))
  · exact c14.trans (frame _ (by intro h; cases h) (by intro h; cases h))
  · exact c15.trans (frame _ (by intro h; cases h) (by intro h; cases h))
  · exact c31.trans (frame _ (by intro h; cases h) (by intro h; cases h))

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.count_path
