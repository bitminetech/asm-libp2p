import Proofs.Copy

namespace Libp2p.Copy

theorem resolved_fit {job : Job} {source state : Nat} {range : Range}
    (layout : Layout job source state) (valid : resolve job source state = some range) :
    range.source + range.count < 2^64 ∧ range.destination + range.count < 2^64 := by
  have result : range.destination + range.count ≤ state + job.stateExtent ∧
      (if job.mode = 0 then range.source + range.count ≤ source + job.sourceExtent
        else range.source + range.count ≤ state + job.stateExtent) := by
    by_cases room : withinExtent job.destinationOffset job.count job.stateExtent = true
    · have dest := (withinExtent_eq ..).mp room
      by_cases separate : job.mode = 0
      · by_cases input : withinExtent job.sourceOffset job.count job.sourceExtent = true
        · have src := (withinExtent_eq ..).mp input
          simp [resolve, room, separate, input] at valid
          subst range
          constructor
          · change state + job.destinationOffset + job.count ≤ state + job.stateExtent
            omega
          · rw [if_pos separate]
            change source + job.sourceOffset + job.count ≤ source + job.sourceExtent
            omega
        · simp [resolve, room, separate, input] at valid
      · by_cases merged : job.mode = 1 ∧ job.sourceExtent = 0 ∧
            (job.destinationOffset ≤ job.sourceOffset ∨ job.sourceOffset + job.count ≤ job.destinationOffset)
        · by_cases input : withinExtent job.sourceOffset job.count job.stateExtent = true
          · have src := (withinExtent_eq ..).mp input
            simp [resolve, room, merged, input] at valid
            subst range
            constructor
            · change state + job.destinationOffset + job.count ≤ state + job.stateExtent
              omega
            · rw [if_neg separate]
              change state + job.sourceOffset + job.count ≤ state + job.stateExtent
              omega
          · simp [resolve, room, merged, input] at valid
        · simp [resolve, room, separate, merged] at valid
    · simp [resolve, room] at valid
  constructor
  · rcases result with ⟨_, src⟩
    split at src
    · exact Nat.lt_of_le_of_lt src layout.sourceAddressable
    · exact Nat.lt_of_le_of_lt src layout.stateAddressable
  · exact Nat.lt_of_le_of_lt result.1 layout.stateAddressable

theorem plan_ranges {job : WordJob} {source state src dst count : Word}
    (layout : Layout job.toJob source.toNat state.toNat)
    (valid : (wordPlan job source state).2 = some (src, dst, count)) :
    ∃ r, resolve job.toJob source.toNat state.toNat = some r ∧
      r.source = src.toNat ∧ r.destination = dst.toNat ∧ r.count = count.toNat := by
  rw [wordPlan_exact] at valid
  cases ref : resolve job.toJob source.toNat state.toNat with
  | none => simp [ref] at valid
  | some r =>
    rw [ref] at valid
    have eq := Option.some.inj valid
    simp only [Prod.mk.injEq] at eq
    have fit := resolved_fit layout ref
    obtain ⟨sr, dt, ct⟩ := eq
    refine ⟨r, rfl, ?_, ?_, ?_⟩
    · rw [← sr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [← dt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [← ct, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem plan_runJob {job : WordJob} {source state : Word} (m : Memory)
    (layout : Layout job.toJob source.toNat state.toNat) :
    (let plan := wordPlan job source state
     (plan.1, match plan.2 with
      | none => m
      | some (src, dst, count) => reference m src.toNat dst.toNat count.toNat)) =
      runJob m job.toJob source.toNat state.toNat := by
  cases resolved : resolve job.toJob source.toNat state.toNat with
  | none =>
    simp [runJob, wordPlan_exact, resolved]
  | some r =>
    have fits := resolved_fit layout resolved
    have sr : r.source < 2^64 := by omega
    have dst : r.destination < 2^64 := by omega
    have count : r.count < 2^64 := by omega
    simp [runJob, wordPlan_exact, resolved, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sr,
      Nat.mod_eq_of_lt dst, Nat.mod_eq_of_lt count]

end Libp2p.Copy
