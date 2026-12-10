import Requirements.ObservedARM64Equal

namespace Libp2p.Observed.ARM64

open Arm64

private theorem serial (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ final, Run base s final ∧ Output s final ∧ final.pc = s.readReg64 .lr ∧
      final.status = .Running ∧ final.sp = s.sp ∧
      (∀ r, r ∉ clobbered → final.readReg64 r = s.readReg64 r) ∧
      (∀ a, Outside (s.readReg64 .x2) 32 a → final.mem.cells a = s.mem.cells a) ∧
      ambient final = ambient s ∧
      StepsUntil (program base) (fun state => state.pc = s.readReg64 .lr) s final := by
  obtain ⟨final, first, returnPC, active, sp, result, bytes, frame, regs, context, sites, _, pathEq, trace⟩ :=
    baseline base s entry.readable entry.code entry.running entry.pc entry.writable entry.returnOutside
  subst sites
  exact ⟨final, trace, ⟨result, bytes⟩, returnPC, active, sp, regs,
    fun a away => frame a (fun i hi => (away i hi).symm), context, first⟩

private theorem termination : TerminationClaim := by
  intro base s entry
  obtain ⟨final, run, _, returnPC, _, _, _, _, _, first⟩ := serial base s entry
  exact ⟨final, run, first, returnPC, path_bound _ _⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · refine ⟨wire_eq_toBytes, ?_⟩
    intro base s entry
    obtain ⟨final, run, output, _⟩ := serial base s entry
    exact ⟨final, run, output⟩
  · intro base s entry
    obtain ⟨final, run, _, pc, active, sp, regs, _⟩ := serial base s entry
    exact ⟨final, run, pc, active, sp, regs⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, _, frame, _⟩ := serial base s entry
    exact ⟨final, run, frame⟩
  · exact termination
  · intro base s entry slots count allowed
    obtain ⟨serial, final, run, schedule, same, pc, active, sp, status, bytes⟩ :=
      scheduled_baseline base s entry.readable entry.code entry.running entry.pc entry.writable
        entry.returnOutside slots count allowed
    exact ⟨serial, final, run, schedule, same, pc, active, sp, ⟨status, bytes⟩⟩
  · intro base s t es et family transport input selector output _
    obtain ⟨sf, hs, _⟩ := serial base s es
    obtain ⟨tf, ht, _⟩ := serial base t et
    refine ⟨sf, tf, hs, ht, public_path s t family transport, ?_⟩
    rw [memoryTrace_public base s es.readable es.writable,
      memoryTrace_public base t et.readable et.writable]
    exact publicMemoryTrace_eq s t family transport input selector output
  · intro base s entry
    obtain ⟨final, run, output, _, _, _, _, _, context, _⟩ := serial base s entry
    exact ⟨final, run, output, context⟩
  · exact ⟨by decide +kernel, termination⟩
  · intro base s entry
    obtain ⟨final, run, _, _, _, _, _, _, context, _⟩ := serial base s entry
    exact ⟨final, run, context⟩

end Libp2p.Observed.ARM64
