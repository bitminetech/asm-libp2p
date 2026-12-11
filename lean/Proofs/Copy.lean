import Models.Copy

namespace Libp2p.Copy

theorem earlier_write_ne_later_read (source destination count i j : Nat)
    (safe : ForwardSafe source destination count) (before : i < j) (inCopy : j < count) :
    destination + i ≠ source + j := by
  unfold ForwardSafe at safe
  rcases safe with lower | separate <;> omega

theorem loop_refines (source destination index left : Nat) (memory : Memory)
    (safe : ForwardSafe source destination (index + left)) (address : Nat) :
    loop source destination index left memory address =
      if Within (destination + index) left address then
        memory (source + (address - destination))
      else memory address := by
  induction left generalizing index memory with
  | zero =>
    have outside : ¬ Within (destination + index) 0 address := by simp [Within]
    simp [loop, outside]
  | succ left ih =>
    have sameTotal : index + (left + 1) = (index + 1) + left := by omega
    have nextSafe : ForwardSafe source destination ((index + 1) + left) := sameTotal ▸ safe
    rw [loop, ih (index + 1) _ nextSafe]
    by_cases first : address = destination + index
    · subst address
      have here : Within (destination + index) (left + 1) (destination + index) := by
        constructor <;> omega
      have outside : ¬ Within (destination + (index + 1)) left (destination + index) := by
        unfold Within; omega
      rw [if_neg outside, if_pos here]
      simp [put]
    · by_cases tail : Within (destination + (index + 1)) left address
      · have inside : Within (destination + index) (left + 1) address := by
          unfold Within at tail ⊢
          omega
        rw [if_pos tail, if_pos inside]
        apply if_neg
        have atRead := earlier_write_ne_later_read source destination (index + (left + 1))
          index (address - destination) safe (by unfold Within at tail; omega)
          (by unfold Within at tail; omega)
        exact Ne.symm atRead
      · have outside : ¬ Within (destination + index) (left + 1) address := by
          unfold Within at tail ⊢
          omega
        rw [if_neg tail, if_neg outside]
        exact if_neg first

theorem loop_reference (memory : Memory) (source destination count : Nat)
    (safe : ForwardSafe source destination count) :
    loop source destination 0 count memory = reference memory source destination count := by
  funext a
  simpa only [Nat.zero_add, Nat.add_zero, reference] using
    loop_refines source destination 0 count memory (by simpa using safe) a

theorem copied_list (memory : Memory) (source destination count : Nat)
    (safe : ForwardSafe source destination count) :
    snapshot (loop source destination 0 count memory) destination count = snapshot memory source count := by
  rw [loop_reference _ _ _ _ safe]
  unfold snapshot
  apply List.map_congr_left
  intro index member
  have bound := List.mem_range.mp member
  have inside : Within destination count (destination + index) := by
    unfold Within
    omega
  simp [reference, inside]

end Libp2p.Copy

namespace Libp2p.Copy

structure Layout (job : Job) (source state : Nat) : Prop where
  sourceAligned : source % 8 = 0
  stateAligned : state % 8 = 0
  sourceAddressable : source + job.sourceExtent < 2^64
  stateAddressable : state + job.stateExtent < 2^64
  disjoint : source + job.sourceExtent ≤ state ∨ state + job.stateExtent ≤ source ∨
    job.sourceExtent = 0

theorem withinExtent_eq (offset count extent : Nat) :
    withinExtent offset count extent = true ↔ offset + count ≤ extent := by
  unfold withinExtent
  simp only [decide_eq_true_eq]
  omega

theorem resolved_bounds (job : Job) (source state : Nat) (range : Range)
    (layout : Layout job source state) (resolved : resolve job source state = some range) :
    ForwardSafe range.source range.destination range.count ∧
      (∀ i, i < range.count → Within state job.stateExtent (range.destination + i)) ∧
      (∀ i, i < range.count →
        if job.mode = 0 then Within source job.sourceExtent (range.source + i)
        else Within state job.stateExtent (range.source + i)) := by
  by_cases dest : withinExtent job.destinationOffset job.count job.stateExtent = true
  · have destFit := (withinExtent_eq ..).mp dest
    by_cases external : job.mode = 0
    · by_cases src : withinExtent job.sourceOffset job.count job.sourceExtent = true
      · have sourceFit := (withinExtent_eq ..).mp src
        simp [resolve, dest, external, src] at resolved
        subst range
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · unfold ForwardSafe
          rcases layout.disjoint with prior | after | empty <;> omega
        · intro i bound
          simp only [Within]
          omega
        · intro i bound
          simp only [external, if_true, Within]
          omega
      · simp [resolve, dest, external, src] at resolved
    · have same : job.mode = 1 ∧ job.sourceExtent = 0 ∧
          (job.destinationOffset ≤ job.sourceOffset ∨ job.sourceOffset + job.count ≤ job.destinationOffset) := by
        by_cases allowed : job.mode = 1 ∧ job.sourceExtent = 0 ∧
            (job.destinationOffset ≤ job.sourceOffset ∨ job.sourceOffset + job.count ≤ job.destinationOffset)
        · exact allowed
        · simp [resolve, dest, external, allowed] at resolved
      by_cases src : withinExtent job.sourceOffset job.count job.stateExtent = true
      · have sourceFit := (withinExtent_eq ..).mp src
        simp [resolve, dest, same, src] at resolved
        subst range
        dsimp only
        obtain ⟨_, _, ordered⟩ := same
        refine ⟨?_, ?_, ?_⟩
        · unfold ForwardSafe
          rcases ordered with lower | disjoint <;> omega
        · intro i bound
          simp only [Within]
          omega
        · intro i bound
          simp only [external, if_false, Within]
          omega
      · simp [resolve, dest, same, src] at resolved
  · simp [resolve, dest] at resolved

theorem rejected_unchanged (memory : Memory) (job : Job) (source state : Nat)
    (rejected : resolve job source state = none) :
    runJob memory job source state = (failureStatus job, memory) := by
  simp [runJob, rejected]

end Libp2p.Copy
