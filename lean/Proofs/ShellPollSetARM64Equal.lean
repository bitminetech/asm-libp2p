import Requirements.ShellPollSetARM64Equal
import Proofs.ShellPollSetARM64Concurrency
import Proofs.ShellPollSetReference

namespace Libp2p.ShellPollSet.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (StepsN applyStateWrites patchState ambient)

theorem observed_steps (layout : Layout) (base : BitVec 64) (s : State) (entry : Entry layout base s) :
    Run layout base s (finalState layout base s) := (execution layout base s entry).1.observed

theorem refinement (layout : Layout) (base : BitVec 64) (s : State) (entry : Entry layout base s) :
    let f := finalState layout base s
    f.readReg64 .x0 = 0#64 ∧ f.mem = referenceMemory layout s ∧
      f.pc = s.readReg64 .lr ∧ f.status = s.status ∧ f.sp = s.sp ∧ f.trace = s.trace ∧
      ambient f = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5] → f.readReg64 (.gpr i) = s.readReg64 (.gpr i)) :=
  (execution layout base s entry).2

private theorem actual_steps (layout : Layout) (base : BitVec 64) (s : State) (entry : Entry layout base s) :
    StepsN (program layout base) 9 s (finalState layout base s) := (execution layout base s entry).1.retires

private theorem instruction_site {layout base s event} (member : event ∈ callTrace layout base s) :
    ∃ i : Fin 9, event =
      eventAt layout base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (record layout s) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  simp [path] at belongs
  omega

private theorem protects_data (layout : Layout) (base : BitVec 64) (s : State)
    (event : Access) (member : event ∈ callTrace layout base s)
    (p : BitVec 64) (n : Nat) (known : event.2 = some (p, n)) (i : Fin n) :
    Protected layout base s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨site, rfl⟩ := instruction_site member
  dsimp [eventAt] at known
  split at known <;> try contradiction
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at known
  all_goals obtain ⟨rfl, rfl⟩ := known
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  · have range : i.val < 8 := by have h := i.isLt; cases layout <;> exact Nat.lt_of_lt_of_le h (by decide)
    exact Or.inr (Or.inl ⟨⟨i.val, range⟩, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (record_contains (Or.inl ⟨i, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨i.val, by have h := i.isLt; omega⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (record_contains (Or.inr (Or.inl ⟨i, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (record_contains (Or.inr (Or.inr ⟨i, rfl⟩)))))))

private theorem protects_code {layout base s event}
    (member : event ∈ callTrace layout base s) (i : Fin 4) :
    Protected layout base s (event.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨site, rfl⟩ := instruction_site member
  apply Or.inl
  exact ⟨⟨4 * site.val + i.val, by omega⟩, by simp [eventAt, BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem padding_frame (s : State) (i : Fin 4) :
    let p := record .windows s
    (referenceMemory .windows s).cells (p + BitVec.ofNat 64 (12 + i.val)) =
      s.mem.cells (p + BitVec.ofNat 64 (12 + i.val)) := by
  let p := record .windows s
  let a := p + BitVec.ofNat 64 (12 + i.val)
  have absent (delta n : Nat) (bound : delta + n ≤ 12) :
      ¬ InBytes a (p + BitVec.ofNat 64 delta) n := by
    rintro ⟨j, eq⟩
    have offset : BitVec.ofNat 64 (12 + i.val) = BitVec.ofNat 64 (delta + j.val) := by
      apply (BitVec.add_right_inj p).mp
      simpa [a, BitVec.ofNat_add, BitVec.add_assoc] using eq
    have values := congrArg BitVec.toNat offset
    simp only [BitVec.toNat_ofNat] at values
    omega
  have socketAbsent : ¬ InBytes a p 8 := by simpa using absent 0 8 (by decide)
  exact (outside_write16 _ _ _ _ (absent 10 2 (by decide))).trans
    ((outside_write16 _ _ _ _ (absent 8 2 (by decide))).trans
      (outside_socket .windows _ _ _ _ socketAbsent))

private theorem peer_frame (s : State) (writes : List (BitVec 64 × BitVec 8)) (a : BitVec 64)
    (separate : ∀ w ∈ writes, a ≠ w.1) :
    (applyStateWrites s writes).mem.cells a = s.mem.cells a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells a = _
    rw [ih (patchState s w.1 w.2) (fun v member => separate v (by simp [member]))]
    exact outside_write8 _ _ _ _ (separate w (by simp))

set_option linter.unusedSimpArgs false in
theorem step_deterministic (layout : Layout) (base : BitVec 64) {s left right : State}
    (a : Step (program layout base) s left) (b : Step (program layout base) s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program layout base).externAt? pc = none := rfl
  cases a <;> cases b <;> simp_all [noHooks]

theorem steps_deterministic (layout : Layout) (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program layout base) n s left) (b : StepsN (program layout base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have same := step_deterministic layout base one other
      subst same
      exact ih tail


private theorem equal_layout (layout : Layout) : Discv5.Baseline.Equal (requirements layout) := by
  constructor
  · intro base s entry
    have result := refinement layout base s entry
    exact ⟨_, observed_steps layout base s entry, result.1, result.2.1⟩
  · intro base s entry
    have result := refinement layout base s entry
    exact ⟨_, observed_steps layout base s entry, result.2.2.1,
      result.2.2.2.2.1, result.2.2.2.1, result.2.2.2.2.2.2.2⟩
  · intro base s entry
    have result := refinement layout base s entry
    refine ⟨_, observed_steps layout base s entry, ?_, ?_, ?_, record_bounds entry.arrayBorrow,
      fun event member => protects_data layout base s event member⟩
    · intro a outside
      rw [result.2.1]
      exact outside_referenceMemory _ _ _ outside
    · intro a
      rw [result.2.1]
      exact (events_perm _ _ _ _).trans ((events_perm _ _ _ _).trans (socket_perm _ _ _ _ _))
    · intro i eq
      rw [result.2.1]
      subst layout
      exact padding_frame s i
  · intro base s entry
    refine ⟨_, observed_steps layout base s entry, actual_steps layout base s entry,
      (refinement layout base s entry).2.2.1, ?_, ?_⟩
    · intro other steps
      exact steps_deterministic _ _ steps (actual_steps layout base s entry)
    · intro event hit eq
      obtain ⟨site, rfl⟩ := instruction_site hit
      exact entry.returnOutside site eq.symm
  · intro base s entry slots count ownership
    have result := refinement layout base s entry
    have run := observed_steps layout base s entry
    refine ⟨_, run, result.2.1, retires_schedule run slots (by simpa [callTrace, path] using count) ?_ ?_, ?_⟩
    · intro w hw event he i eq
      exact (ownership w hw).2 (eq ▸ protects_code he i)
    · intro w hw event he p n access i eq
      exact (ownership w hw).2 (eq ▸ protects_data layout base s event he p n access i)
    · intro i
      dsimp only
      rw [peer_frame _ _ _ (fun w hw eq => (ownership w hw).2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, eq.symm⟩))))))]
      rw [result.2.1]
  · intro base s t es et inputs index
    refine ⟨_, _, observed_steps layout base s es, observed_steps layout base t et, ?_⟩
    simp [callTrace, record, inputs _ (by simp : Reg.x0 ∈ _), inputs _ (by simp : Reg.x1 ∈ _),
      inputs _ (by simp : Reg.x2 ∈ _), inputs _ (by simp : Reg.x3 ∈ _), index]
  · intro base s entry
    have result := refinement layout base s entry
    exact ⟨_, observed_steps layout base s entry, result.2.1, result.1, result.2.2.2.2.2.2.1⟩
  · exact ⟨by cases layout <;> decide, fun base s entry =>
      ⟨_, observed_steps layout base s entry, actual_steps layout base s entry⟩⟩
  · intro base s entry
    have result := refinement layout base s entry
    exact ⟨_, observed_steps layout base s entry, result.2.2.2.2.2.1, result.2.2.2.2.2.2.1⟩

theorem POSIX.equal : Discv5.Baseline.Equal POSIX.requirements := equal_layout .posix
theorem Windows.equal : Discv5.Baseline.Equal Windows.requirements := equal_layout .windows

end Libp2p.ShellPollSet.ARM64
