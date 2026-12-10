import Requirements.YamuxHeaderARM64Equal
import Proofs.YamuxHeaderARM64Ambient
import Proofs.YamuxHeaderARM64Invocation

namespace Libp2p.YamuxHeader.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN)

private theorem write_grants {m : Memory} {p : BitVec 64} (extent : m.canWrite p 12 = true) :
    m.canWrite p 1 = true ∧ m.canWrite (p + 1) 1 = true ∧ m.canWrite (p + 2) 2 = true ∧
    m.canWrite (p + 4) 4 = true ∧ m.canWrite (p + 8) 4 = true := by
  simp [Memory.canWrite, Memory.allPerm, BitVec.add_assoc, Bool.and_eq_true] at extent ⊢
  grind

private theorem step_deterministic (base : BitVec 64) {s t u : State}
    (first : Step (program base) s t) (second : Step (program base) s u) : t = u := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases first <;> cases second <;> simp_all

private theorem steps_deterministic (base : BitVec 64) {n : Nat} {s t u : State}
    (first : StepsN (program base) n s t) (second : StepsN (program base) n s u) : t = u := by
  induction first generalizing u with
  | refl => cases second; rfl
  | step one rest ih =>
    cases second with
    | step two tail =>
      have intermediate := step_deterministic base one two
      cases intermediate
      exact ih tail

private theorem reads {base : BitVec 64} {s : State} (entry : Entry base s) :
    s.mem.canRead (s.readReg64 .x0) 8 = true ∧ s.mem.canRead (s.readReg64 .x1) 8 = true ∧
    s.mem.canRead (s.readReg64 .x2) 8 = true ∧ s.mem.canRead (s.readReg64 .x3) 8 = true :=
  ⟨entry.readable .x0 (by simp), entry.readable .x1 (by simp),
   entry.readable .x2 (by simp), entry.readable .x3 (by simp)⟩

private theorem disjoint_code {base : BitVec 64} {s : State} (entry : Entry base s) :
    ∀ i, i < 12 → ∀ j, j < 56 →
      s.readReg64 .x4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j :=
  fun i hi j hj => entry.codeSeparate ⟨i, hi⟩ ⟨j, hj⟩

private theorem witness (base : BitVec 64) (s : State) (entry : Entry base s) :
    Run base s (executeCall base s) := by
  obtain ⟨r0, r1, r2, r3⟩ := reads entry
  obtain ⟨h0, h1, h2, h4, h8⟩ := write_grants entry.writable
  exact invocation_call_trace entry.running entry.loaded entry.pc r0 r1 r2 r3 h0 h1 h2 h4 h8
    (disjoint_code entry)

private theorem outside_return {base : BitVec 64} {s : State} (entry : Entry base s) :
    ∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr := by
  intro event member
  simp only [callTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | simpa using (entry.returnOutside 0).symm
    | exact (entry.returnOutside 1).symm
    | exact (entry.returnOutside 2).symm
    | exact (entry.returnOutside 3).symm
    | exact (entry.returnOutside 4).symm
    | exact (entry.returnOutside 5).symm
    | exact (entry.returnOutside 6).symm
    | exact (entry.returnOutside 7).symm
    | exact (entry.returnOutside 8).symm
    | exact (entry.returnOutside 9).symm
    | exact (entry.returnOutside 10).symm
    | exact (entry.returnOutside 11).symm
    | exact (entry.returnOutside 12).symm
    | exact (entry.returnOutside 13).symm

private theorem access_footprint (base : BitVec 64) (s : State) :
    ∀ event ∈ callTrace base s, ∀ p n, event.2 = some (p, n) →
      (∃ r ∈ [.x0, .x1, .x2, .x3], p = s.readReg64 r ∧ n = 8) ∨
      (∃ offset : Nat, p = s.readReg64 .x4 + BitVec.ofNat 64 offset ∧ offset + n ≤ 12) := by
  intro event member p n accessed
  simp only [callTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at accessed
  all_goals obtain ⟨rfl, rfl⟩ := accessed
  · exact Or.inl ⟨.x0, by simp, rfl, rfl⟩
  · exact Or.inl ⟨.x1, by simp, rfl, rfl⟩
  · exact Or.inl ⟨.x2, by simp, rfl, rfl⟩
  · exact Or.inl ⟨.x3, by simp, rfl, rfl⟩
  · exact Or.inr ⟨0, by simp, by decide⟩
  · exact Or.inr ⟨1, rfl, by decide⟩
  · exact Or.inr ⟨2, rfl, by decide⟩
  · exact Or.inr ⟨4, rfl, by decide⟩
  · exact Or.inr ⟨8, rfl, by decide⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨r0, r1, r2, r3⟩ := reads entry
    obtain ⟨h0, h1, h2, h4, h8⟩ := write_grants entry.writable
    obtain ⟨status, _, _, _, output⟩ := executeCall_refines base s r0 r1 r2 r3 h0 h1 h2 h4 h8
    exact ⟨_, witness base s entry, by simp [outputBytes, fromWords, length_eq], status, output⟩
  · intro base s entry
    obtain ⟨r0, r1, r2, r3⟩ := reads entry
    obtain ⟨h0, h1, h2, h4, h8⟩ := write_grants entry.writable
    obtain ⟨_, pc, sp, status, _⟩ := executeCall_refines base s r0 r1 r2 r3 h0 h1 h2 h4 h8
    refine ⟨_, witness base s entry, pc, sp, status,
      (executeCall_auxiliary_state base s r0 r1 r2 r3 h0 h1 h2 h4 h8).1, ?_⟩
    intro i i0 i9 i10 i11 i12
    exact executeCall_preserves_register base s i i0 i9 i10 i11 i12 r0 r1 r2 r3 h0 h1 h2 h4 h8
  · intro base s entry
    obtain ⟨r0, r1, r2, r3⟩ := reads entry
    obtain ⟨h0, h1, h2, h4, h8⟩ := write_grants entry.writable
    refine ⟨_, witness base s entry, ?_, ?_, access_footprint base s⟩
    · intro a outside
      exact executeCall_memory_frame base s a r0 r1 r2 r3 h0 h1 h2 h4 h8
        (fun i hi => outside ⟨i, hi⟩)
    · intro a
      exact executeCall_permissions base s a r0 r1 r2 r3 h0 h1 h2 h4 h8
  · intro base s entry
    obtain ⟨r0, r1, r2, r3⟩ := reads entry
    obtain ⟨h0, h1, h2, h4, h8⟩ := write_grants entry.writable
    have run := witness base s entry
    have steps : StepsN (program base) 14 s (executeCall base s) := run.toStepsN
    exact ⟨_, run, steps, fun _ other => steps_deterministic base other steps,
      outside_return entry, (executeCall_refines base s r0 r1 r2 r3 h0 h1 h2 h4 h8).2.1⟩
  · intro base s entry slots size _ code input output
    obtain ⟨r0, r1, r2, r3⟩ := reads entry
    obtain ⟨h0, h1, h2, h4, h8⟩ := write_grants entry.writable
    exact invocation_concurrent_refines entry.running entry.loaded entry.pc r0 r1 r2 r3 h0 h1 h2 h4 h8
      (disjoint_code entry) slots size code input output
  · intro base s t es et publicRegs _
    exact ⟨_, _, witness base s es, witness base t et, callTrace_public base s t
      (publicRegs .x0 (by simp)) (publicRegs .x1 (by simp)) (publicRegs .x2 (by simp))
      (publicRegs .x3 (by simp)) (publicRegs .x4 (by simp))⟩
  · intro base s entry
    obtain ⟨r0, r1, r2, r3⟩ := reads entry
    obtain ⟨h0, h1, h2, h4, h8⟩ := write_grants entry.writable
    obtain ⟨status, _, _, _, memory⟩ := executeCall_refines base s r0 r1 r2 r3 h0 h1 h2 h4 h8
    exact ⟨_, witness base s entry, memory, status, executeCall_ambient base s r0 r1 r2 r3 h0 h1 h2 h4 h8⟩
  · refine ⟨rfl, instructions_timingSafe, ?_⟩
    intro base s entry
    exact ⟨_, witness base s entry, (witness base s entry).toStepsN⟩
  · intro base s entry
    obtain ⟨r0, r1, r2, r3⟩ := reads entry
    obtain ⟨h0, h1, h2, h4, h8⟩ := write_grants entry.writable
    exact ⟨_, witness base s entry, (executeCall_auxiliary_state base s r0 r1 r2 r3 h0 h1 h2 h4 h8).2,
      executeCall_ambient base s r0 r1 r2 r3 h0 h1 h2 h4 h8⟩

end Libp2p.YamuxHeader.ARM64
