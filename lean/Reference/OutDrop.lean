import Reference.Copy

namespace Libp2p.OutDrop

def capacity : Nat := 768

abbrev Byte := UInt8
abbrev Bytes := Nat → Byte

def accepts (length count : Nat) : Prop := count ≤ length ∧ length ≤ capacity

def status (length count : Nat) : Nat :=
  if count ≤ length ∧ length ≤ capacity then 0 else 1

def remaining (length count : Nat) : Nat :=
  if count ≤ length ∧ length ≤ capacity then length - count else length

def payload (before : Bytes) (length count : Nat) : Bytes :=
  fun i => if count ≤ length ∧ length ≤ capacity ∧ i < length - count then before (count + i)
    else before i

def sequence (before : Bytes) (length : Nat) : List Byte :=
  (List.range length).map before

theorem rejected {before : Bytes} {length count : Nat} (invalid : ¬ accepts length count) :
    status length count = 1 ∧ remaining length count = length ∧ payload before length count = before := by
  have wrong : ¬ (count ≤ length ∧ length ≤ capacity) := invalid
  refine ⟨if_neg wrong, if_neg wrong, ?_⟩
  funext i
  exact if_neg (fun h => wrong ⟨h.1, h.2.1⟩)

theorem tail_unchanged (before : Bytes) {length count i : Nat} (outside : remaining length count ≤ i) :
    payload before length count i = before i := by
  by_cases valid : accepts length count
  · have bound : length - count ≤ i := by
      simpa only [remaining, if_pos (show count ≤ length ∧ length ≤ capacity from valid)] using outside
    exact if_neg (fun h => Nat.not_lt_of_ge bound h.2.2)
  · have h := (rejected (before := before) valid).2.2
    rw [h]

theorem exact_suffix (before : Bytes) {length count : Nat} (valid : accepts length count) :
    sequence (payload before length count) (remaining length count) =
      (sequence before length).drop count := by
  have good : count ≤ length ∧ length ≤ capacity := valid
  simp only [remaining, if_pos good, sequence]
  apply List.ext_getElem
  · simp
  · intro i left right
    have fits : i < length - count := by simpa using left
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop, payload,
      if_pos (show count ≤ length ∧ length ≤ capacity ∧ i < length - count from
        ⟨valid.1, valid.2, fits⟩)]

def job (length count : Nat) : Copy.Job :=
  ⟨1, 0, capacity, count, 0, length - count⟩

theorem copy_plan {length count source state : Nat} (valid : accepts length count) :
    Copy.resolve (job length count) source state =
      some ⟨state + count, state, length - count⟩ := by
  have countFits : count ≤ capacity := Nat.le_trans valid.1 valid.2
  have restFits : length - count ≤ capacity := Nat.le_trans (Nat.sub_le _ _) valid.2
  have suffixFits : length - count ≤ capacity - count := Nat.sub_le_sub_right valid.2 count
  simp [Copy.resolve, Copy.withinExtent, job, countFits, restFits, suffixFits]

theorem copy_payload {length count source state : Nat} (valid : accepts length count)
    (before : Copy.Memory) :
    (Copy.runJob before (job length count) source state).1 = 0 ∧
    ∀ i, (Copy.runJob before (job length count) source state).2 (state+i) =
      payload (fun k => before (state+k)) length count i := by
  simp only [Copy.runJob, copy_plan valid]
  refine ⟨True.intro, fun i => ?_⟩
  have address : state + i - state = i := by omega
  simp only [Copy.reference, Copy.Within, Nat.le_add_right, true_and, Nat.add_lt_add_iff_left,
    address, payload, valid.1, valid.2, Nat.add_assoc]

end Libp2p.OutDrop
