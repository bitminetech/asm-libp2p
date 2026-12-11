import Requirements.ByteEqualityX86_64Equal
import Proofs.ByteEqualityX86_64Call

namespace Libp2p.ByteEquality.X86_64

open X86 Discv5.Baseline

private theorem fits {r : Region} {off width : Nat} {write : Bool}
    (valid : r.Valid) (bound : off + width ≤ r.size) :
    Fits r (write, r.base + BitVec.ofNat 64 off, width) := by
  intro i hi
  change i < width at hi
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  have room : r.base.toNat + off < 2 ^ 64 := by omega
  have loc : (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt room]
  change (r.base + BitVec.ofNat 64 off).toNat + i < 2^64 ∧
    r.base.toNat ≤ (r.base + BitVec.ofNat 64 off).toNat + i ∧
    (r.base + BitVec.ofNat 64 off).toNat + i < r.base.toNat + r.size
  rw [loc]
  omega

private theorem loop_member {left right : Val} {start n : Nat} {a : Access}
    (member : a ∈ loopData left right start n) :
    ∃ i, start ≤ i ∧ i < start + n ∧
      (a = (false, left + BitVec.ofNat 64 i, 1) ∨ a = (false, right + BitVec.ofNat 64 i, 1)) := by
  induction n generalizing start with
  | zero => cases member
  | succ n ih =>
    simp only [loopData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (rfl | rfl) | rest
    · exact ⟨start, Nat.le_refl _, by omega, .inl rfl⟩
    · exact ⟨start, Nat.le_refl _, by omega, .inr rfl⟩
    · obtain ⟨i, lo, hi, bound⟩ := ih rest
      exact ⟨i, by omega, by omega, bound⟩

private theorem job_member {j : Descriptor} {job out stack : Val} {a : Access}
    (member : a ∈ (setupSites j).flatMap (fixedData job out stack)) :
    ∃ off : Nat, off + 8 ≤ 40 ∧ a = (false, job + BitVec.ofNat 64 off, 8) := by
  have zero : (false, job, 8) = (false, job + BitVec.ofNat 64 0, 8) := by simp
  unfold setupSites at member
  repeat' (split at member)
  all_goals
    simp only [List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil,
      fixedData, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals
    rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact ⟨0, by decide, zero⟩
    | exact ⟨8, by decide, rfl⟩
    | exact ⟨32, by decide, rfl⟩
    | exact ⟨16, by decide, rfl⟩
    | exact ⟨24, by decide, rfl⟩

theorem data_bounds {base : Val} {s : Cpu} (entry : Entry base s) {a : Access}
    (member : a ∈ callData s) : InBounds s a := by
  unfold callData at member
  rcases List.mem_append.mp member with job | tail
  · obtain ⟨off, bound, rfl⟩ := job_member job
    exact Or.inl (fits (r := jobRegion s) (write := false) entry.jobFit bound)
  · split at tail
    · rename_i good
      rcases List.mem_append.mp tail with loop | last
      · obtain ⟨i, _, inside, position⟩ := loop_member loop
        simp only [Nat.zero_add] at inside
        let j := descriptor s
        change i < j.count.toNat at inside
        have a : j.leftOffset.toNat + i + 1 ≤ (leftRegion s).size := by
          have h := good.1
          change j.leftOffset.toNat + j.count.toNat ≤ (leftRegion s).size at h
          omega
        have b : j.rightOffset.toNat + i + 1 ≤ (rightRegion s).size := by
          have h := good.2
          change j.rightOffset.toNat + j.count.toNat ≤ (rightRegion s).size at h
          omega
        rcases position with rfl | rfl
        · apply Or.inr ∘ Or.inl
          have word : BitVec.ofNat 64 j.leftOffset.toNat = j.leftOffset := by simp
          simpa only [BitVec.ofNat_add, word, ← BitVec.add_assoc, leftRegion, j] using
            fits (r := leftRegion s) (write := false) entry.leftFit a
        · apply Or.inr ∘ Or.inr ∘ Or.inl
          have word : BitVec.ofNat 64 j.rightOffset.toNat = j.rightOffset := by simp
          simpa only [BitVec.ofNat_add, word, ← BitVec.add_assoc, rightRegion, j] using
            fits (r := rightRegion s) (write := false) entry.rightFit b
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
        rcases last with rfl | rfl
        · simpa [InBounds, resultRegion] using fits (off := 0) (width := 8) (write := true)
            entry.resultFit (by simp [resultRegion])
        · apply Or.inr ∘ Or.inr ∘ Or.inr
          simpa [stackRegion] using fits (off := 0) (width := 8) (write := false)
            entry.stackFit (by simp [stackRegion])
    · simp only [List.mem_singleton] at tail
      subst a
      apply Or.inr ∘ Or.inr ∘ Or.inr
      simpa [stackRegion] using fits (off := 0) (width := 8) (write := false)
        entry.stackFit (by simp [stackRegion])

theorem output_frame {base : Val} {s : Cpu} (entry : Entry base s) (a : Val)
    (outside : ¬ (resultRegion s).Contains a) :
    (resultMemory s).read a = s.mem.read a := by
  unfold resultMemory
  split
  · rfl
  · apply Libp2p.VarintLength.X86_64.writeN_outside
    intro i hi hit
    have fit := entry.resultFit
    change s.regs.rcx.toNat + 8 ≤ 2 ^ 64 at fit
    change i < 8 at hi
    have normalized : (s.regs.rcx + BitVec.ofNat 64 i).toNat = s.regs.rcx.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    apply outside
    change s.regs.rcx.toNat ≤ a.toNat ∧ a.toNat < s.regs.rcx.toNat + 8
    rw [hit, normalized]
    omega

end Libp2p.ByteEquality.X86_64
