import Requirements.McSentARM64Equal
import Proofs.McSentARM64Path
import Proofs.McSentARM64Schedule

namespace Libp2p.McSent.ARM64
open Arm64 Libp2p.VarintLength.ARM64
set_option linter.unusedSimpArgs false

private theorem pathBound (i : Input) {site : Nat} (member : site ∈ path i) : site < 23 := by
  by_cases permits : i.sends <;>
    simp [path, permits] at member <;>
    omega

private theorem query_contains (s : State) (j : Fin 8) :
    Contains (input s).query 16 ((input s).query + 8#64 + BitVec.ofNat 64 j.val) := by
  refine ⟨⟨8 + j.val, by have := j.isLt; omega⟩, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem read_bounded {base : Word} {s : State} {bytes peers : Nat}
    (call : CallBoundary base s bytes peers) {event : Observation}
    (seen : event ∈ trace base (input s)) {p : Word} {n : Nat}
    (read : Access.read p n ∈ event.2) (j : Fin n) :
    Contains (input s).query 16 (p + BitVec.ofNat 64 j.val) ∨
    Contains (input s).entry bytes (p + BitVec.ofNat 64 j.val) := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp seen
  simp only [project] at read
  split at read
  all_goals simp at read
  · rcases read with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨⟨j.val, by have := j.isLt; omega⟩, rfl⟩
    · exact .inl (query_contains s j)
  · obtain ⟨rfl, rfl⟩ := read
    apply Or.inr
    have fit := (offset_fits call.geometry).2
    refine ⟨⟨counterOffset (input s).peer + j.val, by have := j.isLt; omega⟩, ?_⟩
    simp [Input.slot, counterPtr, BitVec.ofNat_add, BitVec.add_assoc]
  all_goals simp_all

private theorem actual_steps {base : Word} {s : State} {bytes peers : Nat}
    (entry : CallBoundary base s bytes peers) :
    StepsN (program base) (trace base (input s)).length s (roll s (path (input s))) := by
  simpa only [trace, List.length_map] using (fullLocated entry).retirement

private theorem step_deterministic (base : Word) {s left right : State}
    (a : Step (program base) s left) (b : Step (program base) s right) : left = right := by
  have noHooks (pc : Word) : (program base).externAt? pc = none := rfl
  cases a <;> cases b <;> simp_all [noHooks]

private theorem steps_deterministic (base : Word) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have same := step_deterministic base one other
      subst same
      exact ih tail

private theorem write_cells (s : State) (writes : List Write) (address : Word)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih (patchState s w.1 w.2) (fun z member => separate z (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, separate w (List.mem_cons_self)]

private theorem traceAgreement (base : Word) (i j : Input)
    (entry : i.entry = j.entry) (query : i.query = j.query) (out : i.out = j.out)
    (peer : i.peer = j.peer) (sends : i.sends ↔ j.sends) :
    trace base i = trace base j := by
  have slot : i.slot = j.slot := by simp [Input.slot, entry, peer]
  have projection : project base i = project base j := by
    funext site
    simp only [project]
    split <;> simp_all
  unfold trace path
  rw [projection]
  by_cases sent : i.sends
  · simp [sent, sends.mp sent]
  · have denied : ¬j.sends := fun yes => sent (sends.mpr yes)
    simp [sent, denied]

set_option maxHeartbeats 5000000 in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s bytes peers entry
    obtain ⟨run, frame, status, _⟩ := sequential entry
    exact ⟨_, run, status, by rw [frame]; exact read64_after_write64 _ _ _⟩
  · intro base s bytes peers entry
    obtain ⟨run, _, _, pc, sp, live⟩ := sequential entry
    exact ⟨_, run, pc, sp, live.trans entry.live.symm,
      fun reg keep => (roll_frame s (path (input s)) reg keep).1⟩
  · intro base s bytes peers entry
    obtain ⟨run, frame, _⟩ := sequential entry
    refine ⟨_, run, ?_, ?_, fun _ seen _ _ read j => read_bounded entry seen read j⟩
    · intro addr stateOutside outOutside
      rw [frame]
      unfold Input.finalMemory
      rw [write64_outside _ _ _ _ (fun j eq => outOutside ⟨j, eq⟩)]
      unfold Input.stateAfter
      by_cases yes : (input s).sends
      · rw [if_pos yes]
        have outside : ¬Contains (input s).slot 8 addr := stateOutside.resolve_left (not_not_intro yes)
        exact write64_outside _ _ _ _ (fun j eq => outside ⟨j, eq⟩)
      · rw [if_neg yes]
        rfl
    · intro addr
      rw [frame]
      unfold Input.finalMemory Input.stateAfter
      by_cases yes : (input s).sends
      · rw [if_pos yes]
        simp only [Memory.write64, write8_perm]
        rfl
      · rw [if_neg yes]
        simp only [Memory.write64, write8_perm]
        rfl
  · intro base s bytes peers entry
    obtain ⟨run, _, _, pc, _⟩ := sequential entry
    have steps := actual_steps entry
    refine ⟨_, run, ?_, steps, pc, fun _ other => steps_deterministic base other steps, ?_⟩
    · by_cases yes : (input s).sends <;> simp [trace, path, yes]
    · intro event seen
      obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
      exact (entry.returnOutside ⟨site, pathBound _ member⟩).symm
  · intro base s bytes peers entry slots size apart allowedWrites
    obtain ⟨run, _⟩ := sequential entry
    refine ⟨_, run, schedule run slots size apart (fun w member => (allowedWrites w member).1), ?_⟩
    intro a owned
    apply write_cells
    intro w member same
    rcases owned with state | out
    · exact (allowedWrites w member).2.1 (same ▸ state)
    · exact (allowedWrites w member).2.2.1 (same ▸ out)
  · intro base s t bytes peers es et entry query out peer sends
    exact ⟨_, _, (sequential es).1, (sequential et).1,
      traceAgreement base _ _ entry query out peer sends⟩
  · intro base s bytes peers entry
    obtain ⟨run, frame, status, _⟩ := sequential entry
    exact ⟨_, run, status, frame, (roll_frame s (path (input s)) 30#5 (by decide)).2⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s bytes peers entry
    exact ⟨_, (sequential entry).1, actual_steps entry⟩
  · intro base s bytes peers entry
    have same := (roll_frame s (path (input s)) 30#5 (by decide)).2
    have traceSame := congrArg State.trace same
    exact ⟨_, (sequential entry).1, traceSame, same⟩

end Libp2p.McSent.ARM64
