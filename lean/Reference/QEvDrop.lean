import Reference.Copy

namespace Libp2p.QEvDrop

abbrev Byte := UInt8
abbrev Record := List Byte
abbrev Events := List Record

def partOffset : Nat := 24
def capacity : Nat := 262144

def byteCount : Events → Nat
  | [] => 0
  | record :: rest => record.length + byteCount rest

def encoded : Events → List Byte
  | [] => []
  | record :: rest => record ++ encoded rest

def accepts (events : Events) : Prop :=
  byteCount events ≤ capacity ∧
    ∀ record ∈ events, 16 ≤ record.length ∧ record.length % 8 = 0

def removed (events : Events) (count : Nat) : Nat :=
  byteCount (events.take count)

def remaining (events : Events) (count : Nat) : Events :=
  events.drop count

def status : Nat := 0

theorem byteCount_append (left right : Events) :
    byteCount (left ++ right) = byteCount left + byteCount right := by
  induction left with
  | nil => simp [byteCount]
  | cons record rest ih => simp [byteCount, ih, Nat.add_assoc]

theorem encoded_append (left right : Events) :
    encoded (left ++ right) = encoded left ++ encoded right := by
  induction left with
  | nil => simp [encoded]
  | cons record rest ih => simp [encoded, ih, List.append_assoc]

theorem encoded_length (events : Events) : (encoded events).length = byteCount events := by
  induction events with
  | nil => rfl
  | cons record rest ih => simp [encoded, byteCount, ih]

theorem count_conservation (events : Events) (count : Nat) :
    removed events count + byteCount (remaining events count) = byteCount events := by
  rw [removed, remaining, ← byteCount_append, List.take_append_drop]

theorem encoded_suffix (events : Events) (count : Nat) :
    (encoded events).drop (removed events count) = encoded (remaining events count) := by
  have whole := congrArg encoded (List.take_append_drop count events)
  rw [encoded_append] at whole
  rw [← whole, removed, remaining, ← encoded_length]
  simp

theorem byteCount_lower (events : Events)
    (lengths : ∀ record ∈ events, 16 ≤ record.length) :
    16 * events.length ≤ byteCount events := by
  induction events with
  | nil => simp [byteCount]
  | cons record rest ih =>
      have head := lengths record (by simp)
      have tail := ih (fun entry mem => lengths entry (by simp [mem]))
      simp only [List.length_cons, byteCount]
      omega

theorem bounded_records (events : Events) (admissible : accepts events) :
    events.length ≤ 16384 := by
  have bytes := admissible.1
  have lower := byteCount_lower events (fun record mem => (admissible.2 record mem).1)
  unfold capacity at bytes
  omega

def copyJob (events : Events) (count : Nat) : Copy.Job :=
  ⟨1, 0, partOffset + capacity, partOffset + removed events count, partOffset,
    byteCount (remaining events count)⟩

/-- The retained bytes fit in both views of the one mutable list part. -/
theorem resolve_copy (events : Events) (count source state : Nat)
    (admissible : accepts events) :
    Copy.resolve (copyJob events count) source state =
      some ⟨state + (partOffset + removed events count), state + partOffset,
        byteCount (remaining events count)⟩ := by
  have limit := admissible.1
  have counts := count_conservation events count
  have destination : partOffset ≤ partOffset + capacity ∧
      byteCount (remaining events count) ≤ partOffset + capacity - partOffset := by omega
  have sourceFits : partOffset + removed events count ≤ partOffset + capacity ∧
      byteCount (remaining events count) ≤
        partOffset + capacity - (partOffset + removed events count) := by omega
  have forward : partOffset ≤ partOffset + removed events count := by omega
  have retained : byteCount (remaining events count) ≤ capacity := by omega
  simp [Copy.resolve, Copy.withinExtent, copyJob, destination, sourceFits, forward, retained]

theorem retained_wellFormed (events : Events) (count : Nat) (admissible : accepts events) :
    accepts (remaining events count) := by
  have conservation := count_conservation events count
  have bound := admissible.1
  refine ⟨by omega, ?_⟩
  intro record mem
  exact admissible.2 record (List.mem_of_mem_drop mem)

def writeCount (memory : Copy.Memory) (state count : Nat) : Copy.Memory :=
  fun address =>
    if state + 16 ≤ address ∧ address < state + 24 then
      UInt8.ofNat (count / 2 ^ (8 * (address - (state + 16))))
    else memory address

def resultMemory (memory : Copy.Memory) (state : Nat) (events : Events) (count : Nat) :
    Copy.Memory :=
  fun address =>
    if Copy.Within (state + partOffset) (byteCount (remaining events count)) address then
      memory (address + removed events count)
    else writeCount memory state (byteCount (remaining events count)) address

theorem copy_effect (memory : Copy.Memory) (events : Events) (count source state : Nat)
    (admissible : accepts events) :
    Copy.runJob (writeCount memory state (byteCount (remaining events count)))
      (copyJob events count) source state = (status, resultMemory memory state events count) := by
  unfold Copy.runJob
  rw [resolve_copy events count source state admissible]
  apply congrArg (fun result => (0, result))
  funext address
  unfold Copy.reference resultMemory
  split <;> rename_i inside
  · have bounds : state + partOffset ≤ address := inside.1
    have sourceAddress :
        state + (partOffset + removed events count) + (address - (state + partOffset)) =
          address + removed events count := by omega
    change writeCount memory state (byteCount (remaining events count))
          (state + (partOffset + removed events count) + (address - (state + partOffset))) = _
    rw [sourceAddress]
    unfold writeCount
    unfold partOffset at bounds
    split <;> rename_i header
    · omega
    · rfl
  · rfl

theorem result_frame (memory : Copy.Memory) (state address : Nat)
    (events : Events) (count : Nat)
    (countApart : ¬ Copy.Within (state + 16) 8 address)
    (dataApart : ¬ Copy.Within (state + partOffset) (byteCount (remaining events count)) address) :
    resultMemory memory state events count address = memory address := by
  unfold resultMemory
  rw [if_neg dataApart]
  unfold writeCount
  rw [if_neg]
  intro inside
  exact countApart ⟨inside.1, by have := inside.2; omega⟩

theorem result_matches_suffix (memory : Copy.Memory) (state : Nat)
    (events : Events) (count : Nat)
    (contents : ∀ i : Fin (encoded events).length,
      memory (state + partOffset + i.val) = (encoded events)[i.val])
    (index : Fin (encoded (remaining events count)).length) :
    resultMemory memory state events count (state + partOffset + index.val) =
      (encoded (remaining events count))[index.val] := by
  have size : index.val < byteCount (remaining events count) :=
    (encoded_length (remaining events count)) ▸ index.isLt
  have destination : Copy.Within (state + partOffset) (byteCount (remaining events count))
      (state + partOffset + index.val) := ⟨by omega, by omega⟩
  have countEq := count_conservation events count
  have source : removed events count + index.val < (encoded events).length := by
    exact Nat.lt_of_lt_of_eq (by omega : removed events count + index.val < byteCount events)
      (encoded_length events).symm
  rw [resultMemory, if_pos destination]
  have order : state + partOffset + index.val + removed events count =
      state + partOffset + (removed events count + index.val) := by omega
  rw [order, contents ⟨_, source⟩]
  have tail := encoded_suffix events count
  have atIndex := congrArg (fun list : List Byte => list[index.val]?) tail
  dsimp only at atIndex
  rw [List.getElem?_drop, List.getElem?_eq_getElem source,
    List.getElem?_eq_getElem index.isLt] at atIndex
  exact Option.some.inj atIndex

end Libp2p.QEvDrop
