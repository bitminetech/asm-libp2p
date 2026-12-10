import Requirements.ObservedRISCV64Equal

namespace Libp2p.Observed.RISCV64

private theorem serial {p s base address selector out ret} (entry : Entry p s base address selector out ret) :
    ∃ final, Run p base address selector ret s final ∧ (Path p s address selector).length ≤ 135 ∧
      Frame p (outputRegion out) s final ∧ final.regs.get? .PC = some ret ∧
      Output p s final address selector out := by
  obtain ⟨final, steps, first, bound, same, frame, pc, status, output⟩ := baseline entry
  subst steps
  exact ⟨final, first, bound, frame, pc, ⟨status, output⟩⟩

private theorem termination : TerminationClaim := by
  intro p s base address selector out ret entry
  obtain ⟨final, run, bound, _, pc, _⟩ := serial entry
  exact ⟨final, run, bound, pc⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · refine ⟨wire_eq_toBytes, ?_⟩
    intro p s base address selector out ret entry
    obtain ⟨final, run, _, _, _, output⟩ := serial entry
    exact ⟨final, run, output⟩
  · intro p s base address selector out ret entry
    obtain ⟨final, run, _, frame, pc, _⟩ := serial entry
    exact ⟨final, run, pc, frame.stable.1⟩
  · intro p s base address selector out ret entry
    obtain ⟨final, run, _, frame, _⟩ := serial entry
    exact ⟨final, run, frame⟩
  · exact termination
  · intro p s base address selector out ret entry slots count safe
    obtain ⟨serial, final, steps, run, _, path, schedule, same, pc, status, bytes⟩ :=
      scheduled_baseline entry slots count safe
    subst steps
    exact ⟨serial, final, run, schedule, same, pc, ⟨status, bytes⟩⟩
  · intro p s t base address selector out ret es et family transport
    obtain ⟨sf, ss, hs, _, stepsS, _, pcS, _⟩ := actual_observed_replay es
    obtain ⟨tf, ts, ht, _, stepsT, _, pcT, _⟩ := actual_observed_replay et
    subst ss ts
    exact ⟨sf, tf, hs.closed.serial.first_return pcS es.returnOutside,
      ht.closed.serial.first_return pcT et.returnOutside, hs.observed, ht.observed,
      by simp [Path, family, transport], by simp [DataPath, family, transport]⟩
  · intro p s base address selector out ret entry
    obtain ⟨final, run, _, frame, _, output⟩ := serial entry
    exact ⟨final, run, output, frame.stable.1⟩
  · exact ⟨by decide +kernel, termination⟩
  · intro p s base address selector out ret entry
    obtain ⟨final, run, _, frame, _⟩ := serial entry
    exact ⟨final, run, frame.stable.1.effects⟩

end Libp2p.Observed.RISCV64
