import Requirements.VarintLengthARM64Equal
import Proofs.VarintLengthARM64
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.VarintLength.ARM64
open Arm64

private theorem witness (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ final n, Run base s final ∧ n ≤ 52 ∧ StepsN (program base) n s final ∧
      (∀ other, StepsN (program base) n s other → other = final) ∧
      final.mem = s.mem.write64 (s.readReg64 .x1) (BitVec.ofNat 64 (value s)) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧ ambient final = ambient s ∧
      (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i) := by
  obtain ⟨final, n, bound, steps, deterministic, observed, output, status, ret, sp, state, environment, regs⟩ :=
    invoke_refinement_traced entry.loaded entry.running entry.pc entry.readable entry.writable entry.codeSeparate
  exact ⟨final, n, observed, bound, steps, deterministic, output, status, ret, sp, state, environment, regs⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨f, n, run, bound, steps, deterministic, output, status, rest⟩ := witness base s entry
    exact ⟨f, run, output, by rw [output, read64_after_write64], status⟩
  · intro base s entry
    obtain ⟨f, n, run, bound, steps, deterministic, output, status, ret, sp, state, environment, regs⟩ := witness base s entry
    exact ⟨f, run, ret, sp, state, regs⟩
  · intro base s entry
    obtain ⟨f, n, run, bound, steps, deterministic, output, rest⟩ := witness base s entry
    refine ⟨f, run, output, ?_⟩
    intro event member
    simp only [trace, callTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatten, List.mem_replicate, iterationTrace, finishTrace] at member
    rcases member with (member | member) | member
    · rcases member with rfl | rfl <;> simp
    · obtain ⟨xs, ⟨_, rfl⟩, member⟩ := member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases member with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro base s entry
    obtain ⟨f, n, run, bound, steps, deterministic, rest⟩ := witness base s entry
    refine ⟨f, n, run, bound, steps, deterministic, ?_⟩
    intro event member
    simp only [trace, callTrace, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatten, List.mem_replicate, iterationTrace, finishTrace] at member
    have absent (i : Fin 10) := (entry.returnOutside i).symm
    rcases member with (member | member) | member
    · rcases member with rfl | rfl
      · simpa using absent 0
      · simpa using absent 1
    · obtain ⟨xs, ⟨_, rfl⟩, member⟩ := member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · simpa using absent 2
      · simpa using absent 3
      · simpa using absent 4
      · simpa using absent 5
      · simpa using absent 6
    · rcases member with rfl | rfl | rfl | rfl | rfl
      · simpa using absent 2
      · simpa using absent 3
      · simpa using absent 7
      · simpa using absent 8
      · simpa using absent 9
  · refine ⟨?_, write64_commute, read64_write64_disjoint, writes_commute, read64_writes_disjoint, ?_, ?_, ?_⟩
    intro base s entry
    obtain ⟨f, n, run, bound, steps, deterministic, output, status, ret, sp, state, environment, regs⟩ := witness base s entry
    exact ⟨f, run, environment⟩
    · intro base s t events a b run code data
      exact retires_patch run a b code data
    · intro base s mid t before after a b frontRun tailRun code data
      exact retires_insert_peer frontRun tailRun a b code data
    · intro base s t events slots run size code data
      exact retires_schedule run slots size code data
  · intro base s t es et input output contents
    obtain ⟨sf, ns, sr, rest⟩ := witness base s es
    obtain ⟨tf, nt, tr, rest⟩ := witness base t et
    refine ⟨sf, tf, sr, tr, ?_⟩
    unfold trace value
    rw [contents, input, output]
  · intro base s entry
    obtain ⟨f, n, run, bound, steps, deterministic, output, status, ret, sp, state, environment, regs⟩ := witness base s entry
    exact ⟨f, run, output, environment⟩
  · refine ⟨by decide, by decide, ?_⟩
    intro base s entry
    obtain ⟨f, n, run, bound, steps, rest⟩ := witness base s entry
    exact ⟨f, n, run, bound, steps⟩
  · intro base s entry
    obtain ⟨f, n, run, bound, steps, deterministic, output, status, ret, sp, state, environment, regs⟩ := witness base s entry
    exact ⟨f, run, environment⟩

end Libp2p.VarintLength.ARM64
