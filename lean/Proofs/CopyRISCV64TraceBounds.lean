import Proofs.CopyRISCV64Reference

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def AccessWithin (inputs : List Region) (output : Region) (access : DataAccess) : Prop :=
  if access.write then Span output access.address access.width
  else ∃ r ∈ inputs, Span r access.address access.width

theorem copyAccesses_within {width n : Nat} {src dst : Address}
    {inputs : List Region} {output : Region}
    (readable : ∃ r ∈ inputs, Span r src (width * n))
    (writable : Span output dst (width * n)) :
    ∀ access ∈ copyAccesses width n src dst, AccessWithin inputs output access := by
  induction n generalizing src dst with
  | zero => simp [copyAccesses]
  | succ n ih =>
    intro access member
    obtain ⟨input, registered, span⟩ := readable
    simp only [copyAccesses, List.mem_cons] at member
    rcases member with rfl | rfl | later
    · exact ⟨input, registered, fun i hi => span i (by change i < width at hi; rw [Nat.mul_succ]; omega)⟩
    · exact fun i hi => writable i (by change i < width at hi; rw [Nat.mul_succ]; omega)
    · exact ih ⟨input, registered, span_slice span (by rw [Nat.mul_succ]; omega)⟩
        (span_slice writable (by rw [Nat.mul_succ]; omega)) _ later

theorem fullPayloadAccess_within {src dst count : Word} {inputs : List Region} {output : Region}
    (readable : ∃ r ∈ inputs, Span r src count.toNat) (writable : Span output dst count.toNat) :
    ∀ access ∈ fullPayloadAccess src dst count, AccessWithin inputs output access := by
  let words := wideCount (wide src dst) count.toNat
  have fit : 8 * words ≤ count.toNat := by
    dsimp [words, wideCount]
    split
    · omega
    · simp
  obtain ⟨input, member, span⟩ := readable
  intro access hit
  change access ∈ copyAccesses 8 words src dst ++ copyAccesses 1 _ _ _ at hit
  rcases List.mem_append.mp hit with inWords | inTail
  · exact copyAccesses_within ⟨input, member, fun i hi => span i (by omega)⟩
      (fun i hi => writable i (by omega)) access inWords
  · exact copyAccesses_within ⟨input, member, span_slice span (by omega)⟩
      (span_slice writable (by omega)) access inTail

theorem validationAccess_within {job : WordJob} {arg : Address} {inputs : List Region} {output : Region}
    (reads : DescriptorReads inputs arg) :
    ∀ access ∈ validationAccess job arg, AccessWithin inputs output access := by
  intro access hit
  unfold validationAccess at hit
  obtain ⟨offset, listed, rfl⟩ := List.mem_map.mp hit
  have known : offset ∈ ([0, 8, 16, 24, 32, 40] : List (BitVec 12)) := by
    repeat' (split at listed <;> skip)
    all_goals simp [List.mem_cons] at listed ⊢
    all_goals rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (reads offset known).1

theorem callAccess_within {job : WordJob} {arg src dst : Address} {inputs : List Region}
    (layout : Layout job.toJob src.toNat dst.toNat)
    (reads : DescriptorReads inputs arg)
    (sourceInput : (⟨src, job.sourceExtent.toNat⟩ : Region) ∈ inputs)
    (stateInput : (⟨dst, job.stateExtent.toNat⟩ : Region) ∈ inputs) :
    ∀ access ∈ callAccess job arg src dst, AccessWithin inputs ⟨dst, job.stateExtent.toNat⟩ access := by
  intro access member
  unfold callAccess callAccessPlan at member
  rcases List.mem_append.mp member with descriptor | payload
  · exact validationAccess_within reads _ descriptor
  · cases h : (wordPlan job src dst).2
    · rw [h] at payload
      exact False.elim (List.not_mem_nil payload)
    · rename_i tuple
      obtain ⟨source, destination, count⟩ := tuple
      rw [h] at payload
      obtain ⟨readable, writable⟩ := resolvedSpans layout sourceInput stateInput h
      exact fullPayloadAccess_within readable writable _ payload

theorem site_exec_footprint {base : Address} (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (i : Index) : Span ⟨base, executableExtent⟩ (sitePC base i) 4 :=
  code_span base valid _ 4 (site_bounds (siteMember i)).1

theorem repeatedBody_length (body : List Index) (n : Nat) :
    (List.replicate n body).flatten.length = n * body.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    omega

theorem validationTrace_length (job : WordJob) : (validationTrace job).length ≤ 23 := by
  have dest : (destinationCheckTrace job.stateExtent job.destinationOffset).length ≤ 3 := by
    unfold destinationCheckTrace
    split <;> decide
  have read (extent : Word) : (sourceCheckTrace extent job.sourceOffset).length ≤ 3 := by
    unfold sourceCheckTrace
    split <;> decide
  have overlap : (overlapTrace job.sourceOffset job.destinationOffset).length ≤ 3 := by
    unfold overlapTrace
    split <;> decide
  have readSource := read job.sourceExtent
  have readState := read job.stateExtent
  unfold validationTrace
  repeat' (split <;> skip)
  all_goals simp only [List.length_append, List.length_cons, List.length_nil]
  all_goals omega

theorem fullPayloadTrace_length (src dst count : Word) :
    (fullPayloadTrace src dst count).length ≤ 6 + 7 * count.toNat := by
  have words : 8 * (count.toNat / 8) ≤ count.toNat := by omega
  cases h : wide src dst <;>
    simp [fullPayloadTrace, wideCount, h, wordBody, byteBody] <;> omega

theorem callTrace_length (job : WordJob) (src dst : Word) :
    (callTrace job src dst).length ≤ 31 + 7 * job.count.toNat := by
  have validation := validationTrace_length job
  unfold callTrace callTracePlan
  rw [List.length_append]
  cases known : (wordPlan job src dst).2
  · change (validationTrace job).length +
      (if (wordPlan job src dst).1 = 1 then ([43, 44] : List Index) else [45, 46]).length ≤ _
    split <;> change (validationTrace job).length + 2 ≤ _ <;> omega
  · rename_i tuple
    obtain ⟨source, destination, count⟩ := tuple
    have same : count = job.count := by
      unfold wordPlan at known
      repeat' (split at known <;> skip)
      all_goals simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at known
      all_goals exact known.2.2.symm
    subst count
    have payload := fullPayloadTrace_length source destination job.count
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end Libp2p.Copy.RISCV64
