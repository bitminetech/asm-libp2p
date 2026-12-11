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
