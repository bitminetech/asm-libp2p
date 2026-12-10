import Requirements.NoiseNonceARM64Equal
import Proofs.NoiseNonceARM64Concurrency

namespace Libp2p.NoiseNonce.ARM64
open Arm64

private theorem witness {base : BitVec 64} {s : State} (entry : Entry base s) :
    ∃ final, Run base s final ∧
      final.mem = writeOutput s ∧ final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i) :=
  execution entry.loaded entry.running entry.pc entry.readable entry.writable entry.writableNext entry.codeSeparate

private theorem outputApart (p : BitVec 64) (i j : Fin 8) :
    p + BitVec.ofNat 64 i.val ≠ p + 8 + BitVec.ofNat 64 j.val := by
  intro h
  have diff := congrArg (fun x : BitVec 64 => x - p) h
  change (p + BitVec.ofNat 64 i.val) - p =
    (p + 8 + BitVec.ofNat 64 j.val) - p at diff
  rw [BitVec.add_assoc, BitVec.add_comm p, BitVec.add_sub_cancel,
    BitVec.add_comm p, BitVec.add_sub_cancel] at diff
  have eq : BitVec.ofNat 64 i.val = BitVec.ofNat 64 (8 + j.val) := by
    rw [BitVec.ofNat_add]
    exact diff
  have nat := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at nat
  omega

private theorem outputMatches {s final : State} (mem : final.mem = writeOutput s)
    (status : final.readReg64 .x0 = 0) :
    outcome s final = reference (UInt64.ofBitVec (counter s)) := by
  unfold outcome
  rw [mem, status]
  dsimp only [writeOutput]
  rw [VarintLength.ARM64.read64_write64_disjoint _ _ _ _ (outputApart _),
    VarintLength.ARM64.read64_after_write64, VarintLength.ARM64.read64_after_write64]
  exact congrArg (fun v => (v, (0 : UInt64))) (words_match_reference (counter s))

private theorem toSteps {base : BitVec 64} {s final : State} {events : List Event}
    (run : Retires (program base) s events final) : StepsN (program base) events.length s final := by
  induction run with
  | done => exact .refl _
  | next running fetched _ _ _ ih => exact .step (.exec running fetched) ih

set_option linter.unusedSimpArgs false in
private theorem oneDeterministic {base : BitVec 64} {s left right : State}
    (first : Step (program base) s left) (second : Step (program base) s right) :
    left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases first <;> cases second <;> simp_all [noHooks]

private theorem deterministic {base : BitVec 64} {s f g : State} {n : Nat}
    (left : StepsN (program base) n s f) (right : StepsN (program base) n s g) : f = g := by
  induction left generalizing g with
  | refl => cases right; rfl
  | step l rest ih =>
    cases right with
    | step r tail =>
      have same := oneDeterministic l r
      subst same
      exact ih tail

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, run, mem, status, _⟩ := witness entry
    exact ⟨final, run, outputMatches mem status⟩
  · intro base s entry
    obtain ⟨final, run, _, _, ret, frame, regs⟩ := witness entry
    exact ⟨final, run, ret, (show (ambient final).sp = (ambient s).sp from congrArg State.sp frame), regs⟩
  · intro base s entry
    obtain ⟨final, run, mem, _⟩ := witness entry
    refine ⟨final, run, ?_, ?_⟩
    · intro event member
      simp only [observed, trace, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro a apart
      rw [mem]
      unfold writeOutput
      rw [VarintLength.ARM64.write64_outside, VarintLength.ARM64.write64_outside]
      · intro i; exact apart ⟨i, by omega⟩
      · intro i
        simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart ⟨8 + i.val, by omega⟩
  · intro base s entry
    obtain ⟨final, run, _⟩ := witness entry
    have steps : StepsN (program base) 7 s final := toSteps run
    refine ⟨final, run, steps, fun other otherSteps => deterministic otherSteps steps, ?_⟩
    intro event member
    simp only [observed, trace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [offset] using (entry.returnOutside 0).symm
    · exact (entry.returnOutside 1).symm
    · exact (entry.returnOutside 2).symm
    · exact (entry.returnOutside 3).symm
    · exact (entry.returnOutside 4).symm
    · exact (entry.returnOutside 5).symm
    · exact (entry.returnOutside 6).symm
  · intro base s entry
    obtain ⟨final, run, _⟩ := witness entry
    exact ⟨final, run, fun slots size code data => retires_schedule run slots size code data⟩
  · intro base s t es et input output
    obtain ⟨sf, sr, _⟩ := witness es
    obtain ⟨tf, tr, _⟩ := witness et
    exact ⟨sf, tf, sr, tr, by unfold observed; rw [input, output]⟩
  · intro base s entry
    obtain ⟨final, run, mem, status, _⟩ := witness entry
    exact ⟨final, run, mem, outputMatches mem status⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, frame, _⟩ := witness entry
    exact ⟨final, run, frame⟩

end Libp2p.NoiseNonce.ARM64
