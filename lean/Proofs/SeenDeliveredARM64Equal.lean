import Requirements.SeenDeliveredARM64Equal
import Proofs.SeenDeliveredARM64Path
import Proofs.SeenDeliveredARM64Schedule

namespace Libp2p.SeenDelivered.ARM64
open Arm64 Libp2p.VarintLength.ARM64

private theorem contains_add (base : Word) (extent offset width : Nat) (j : Fin width)
    (fits : offset + width ≤ extent) :
    Contains base extent (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j.val) :=
  ⟨⟨offset + j.val, by have := j.isLt; omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

set_option linter.unusedSimpArgs false

private theorem scan_read_bounded (base query output table peer : Word) (cursor : Nat)
    (entries : List (BitVec 16)) (bound : cursor + 2 * entries.length ≤ 2 * capacity)
    {event : Observation}
    (seen : event ∈ projectedPath base query output (table + BitVec.ofNat 64 cursor) (scanSites peer entries))
    {p : Word} {n : Nat} (read : Access.read p n ∈ event.2) (j : Fin n) :
    Contains table (2 * capacity) (p + BitVec.ofNat 64 j.val) := by
  induction entries generalizing cursor with
  | nil =>
    simp [scanSites, projectedPath, projected] at seen
    rcases seen with rfl | rfl | rfl | rfl <;> simp at read
  | cons slot tail ih =>
    have now := contains_add table (2 * capacity) cursor 2
    have room : cursor + 2 * tail.length + 2 ≤ 2 * capacity := by simpa [Nat.mul_add] using bound
    by_cases hit : slot.zeroExtend 64 = peer
    · simp [scanSites, hit, projectedPath, projected] at seen
      rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at read
      obtain ⟨rfl, rfl⟩ := read
      exact now j (by omega)
    · simp only [scanSites, if_neg hit, List.cons_append] at seen
      simp [projectedPath, projected] at seen
      rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | later
      all_goals try solve | simp at read
      · obtain ⟨rfl, rfl⟩ : p = table + BitVec.ofNat 64 cursor ∧ n = 2 := by simpa using read
        exact now j (by omega)
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at later
        exact ih (cursor + 2) (by omega) later

private theorem read_bounded {base : Word} {s : State} {entries : List (BitVec 16)}
    (entry : CallBoundary base s entries) {event : Observation}
    (seen : event ∈ events base s entries) {p : Word} {n : Nat}
    (read : Access.read p n ∈ event.2) (j : Fin n) :
    Contains (s.readReg64 .x0) 16 (p + BitVec.ofNat 64 j.val) ∨
    Contains (s.readReg64 .x1) (2 * capacity) (p + BitVec.ofNat 64 j.val) := by
  simp [events, projectedPath, projected] at seen
  rcases seen with rfl | rfl | later
  · obtain ⟨rfl, rfl⟩ : p = s.readReg64 .x0 + 8#64 ∧ n = 8 := by simpa using read
    exact Or.inl (contains_add _ _ 8 8 j (by decide))
  · obtain ⟨rfl, rfl⟩ : p = s.readReg64 .x0 ∧ n = 8 := by simpa using read
    exact Or.inl ⟨⟨j.val, by have := j.isLt; omega⟩, rfl⟩
  · apply Or.inr
    have fit : 0 + 2 * entries.length ≤ 2 * capacity := by
      have := entry.layout.countFits
      omega
    exact scan_read_bounded base (s.readReg64 .x0) (s.readReg64 .x2) (s.readReg64 .x1)
      (s.mem.read64 (s.readReg64 .x0)) 0 entries fit (by simpa using later) read j

private theorem scan_length (peer : Word) (entries : List (BitVec 16)) :
    (scanSites peer entries).length ≤ 6 * entries.length + 9 := by
  induction entries with
  | nil => simp [scanSites]
  | cons slot tail ih =>
    by_cases hit : slot.zeroExtend 64 = peer <;> simp [scanSites, hit] <;> omega

private theorem scan_write (base query output table peer : Word) (entries : List (BitVec 16)) :
    ∃ event ∈ projectedPath base query output table (scanSites peer entries),
      Access.write output 8 ∈ event.2 := by
  induction entries generalizing table with
  | nil => exact ⟨(base + 44#64, [.write output 8]), by simp [scanSites, projectedPath, projected], by simp⟩
  | cons slot tail ih =>
    by_cases hit : slot.zeroExtend 64 = peer
    · exact ⟨(base + 36#64, [.write output 8]), by simp [scanSites, hit, projectedPath, projected], by simp⟩
    · obtain ⟨event, seen, write⟩ := ih (table + 2)
      refine ⟨event, ?_, write⟩
      simp [scanSites, hit, projectedPath]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr seen)))))

private theorem observed_sites {base : Word} {s : State} {path : List Nat}
    (located : Located base s path) {event : Observation} (seen : event ∈ observePath s path) :
    ∃ i : Fin 14, event.1 = base + BitVec.ofNat 64 (4 * i.val) := by
  induction path generalizing s with
  | nil => cases seen
  | cons i rest ih =>
    obtain ⟨bound, pc, grant, image, running, next⟩ := located
    simp only [observePath, List.mem_cons] at seen
    rcases seen with rfl | later
    · exact ⟨⟨i, bound⟩, pc⟩
    · exact ih next later

private theorem observe_length (s : State) (path : List Nat) :
    (observePath s path).length = path.length := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [observePath, List.length_cons, ih]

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


private theorem run_exact {base : Word} {s : State} {entries : List (BitVec 16)}
    (entry : CallBoundary base s entries) :
    Run base s (roll s (callSites s entries)) entries := by
  obtain ⟨location, observations, _⟩ := full_path entry
  rw [Run, ← observations]
  exact location.observed

private theorem actual_steps {base : Word} {s : State} {entries : List (BitVec 16)}
    (entry : CallBoundary base s entries) :
    StepsN (program base) (events base s entries).length s (roll s (callSites s entries)) := by
  obtain ⟨location, observations, _⟩ := full_path entry
  rw [← observations, observe_length]
  exact location.retirement

set_option linter.unusedSimpArgs false in
private theorem step_deterministic (base : BitVec 64) {s left right : State}
    (a : Step (program base) s left) (b : Step (program base) s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases a <;> cases b <;> simp_all [noHooks]

private theorem steps_deterministic (base : BitVec 64) {n : Nat} {s left right : State}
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

set_option maxHeartbeats 8000000 in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entries entry
    obtain ⟨_, _, frame, _, status, _, _⟩ := full_path entry
    exact ⟨_, run_exact entry, status, by rw [frame, read64_after_write64]; rfl⟩
  · intro base s entries entry
    obtain ⟨_, _, _, pc, _, same, registers⟩ := full_path entry
    have sp := congrArg State.sp same
    have live := congrArg State.status same
    exact ⟨_, run_exact entry, pc, sp, live, registers⟩
  · intro base s entries entry
    obtain ⟨_, _, frame, _, _, _, _⟩ := full_path entry
    refine ⟨_, run_exact entry, ?_, ?_, fun _ seen _ _ rd j => read_bounded entry seen rd j⟩
    · intro a outside
      rw [frame]
      exact write64_outside _ _ _ _ (fun j eq => outside ⟨j, eq⟩)
    · intro a
      rw [frame]
      simp only [Memory.write64, write8_perm]
  · intro base s entries entry
    obtain ⟨location, observations, _, pc, _, _, _⟩ := full_path entry
    have steps := actual_steps entry
    refine ⟨_, run_exact entry, ?_, steps, pc, fun _ other => steps_deterministic base other steps, ?_⟩
    · rw [← observations, observe_length]
      have len := scan_length (s.mem.read64 (s.readReg64 .x0)) entries
      simp only [callSites, List.length_cons]
      omega
    · intro event seen
      rw [← observations] at seen
      obtain ⟨i, site⟩ := observed_sites location seen
      rw [site]
      exact (entry.returnOutsideLeaf i).symm
  · intro base s entries entry slots size apart allowed
    refine ⟨_, run_exact entry, schedule (run_exact entry) slots size apart
      (fun w member => (allowed w member).1), ?_⟩
    intro j
    apply write_cells
    intro w member
    obtain ⟨event, seen, write⟩ := scan_write base (s.readReg64 .x0) (s.readReg64 .x2)
      (s.readReg64 .x1) (s.mem.read64 (s.readReg64 .x0)) entries
    have inTrace : event ∈ events base s entries := by
      simp only [events, projectedPath, if_neg (by decide : 0 ≠ 3), if_neg (by decide : 1 ≠ 3), List.mem_cons]
      exact Or.inr (Or.inr seen)
    exact (apart w member event inTrace).2 _ _ (Or.inr write) j
  · intro base s t entries es et query table output key
    exact ⟨_, _, run_exact es, run_exact et, by rw [events, events, key, query, table, output]⟩
  · intro base s entries entry
    obtain ⟨_, _, frame, _, status, same, _⟩ := full_path entry
    exact ⟨_, run_exact entry, status, frame, same⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entries entry
    exact ⟨_, run_exact entry, actual_steps entry⟩
  · intro base s entries entry
    obtain ⟨_, _, _, _, _, same, _⟩ := full_path entry
    have trace := congrArg State.trace same
    exact ⟨_, run_exact entry, trace, same⟩

end Libp2p.SeenDelivered.ARM64
