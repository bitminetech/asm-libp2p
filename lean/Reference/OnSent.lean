import Reference.Conn

namespace Libp2p.OnSent

open Conn

abbrev Word := BitVec 64

def eventBytes : Nat := 32
def connectionField : Nat := 16
def countField : Nat := 24
def inflightField : Nat := 144

structure Event where
  connection : Word
  count : Word

structure Input where
  geometry : Conn.Geometry
  event : Event

structure Change where
  address : Nat
  value : Word

def subtract (inFlight count : Word) : Word :=
  BitVec.ofNat 64 (inFlight.toNat - count.toNat)

def reference (input : Input) (words : Nat → Word) : Option Change :=
  let slot := Conn.lookup input.geometry words input.event.connection
  if slot = 0 then none
  else
    let address := slot + inflightField
    some ⟨address, subtract (words address) input.event.count⟩

def status (change : Option Change) : Word :=
  match change with
  | none => 2
  | some _ => 0

def result (input : Input) (words : Nat → Word) (address : Nat) : Word :=
  match reference input words with
  | none => words address
  | some update => if address = update.address then update.value else words address

theorem subtract_toNat (old count : Word) :
    (subtract old count).toNat = old.toNat - count.toNat := by
  rw [subtract, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) old.isLt)]

theorem subtract_eq_clamp (old count : Word) :
    subtract old count = old - (if count.toNat < old.toNat then count else old) := by
  apply BitVec.eq_of_toNat_eq
  rw [subtract_toNat]
  by_cases h : count.toNat < old.toNat
  · simp only [if_pos h]
    rw [BitVec.toNat_sub_of_le (show count ≤ old from Nat.le_of_lt h)]
  · simp only [if_neg h, BitVec.sub_self, BitVec.toNat_zero]
    exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)

theorem reference_miss {input : Input} {words : Nat → Word}
    (miss : Conn.lookup input.geometry words input.event.connection = 0) :
    reference input words = none ∧ status (reference input words) = 2 ∧
      result input words = words := by
  have h : reference input words = none := by simp [reference, miss]
  exact ⟨h, by rw [h]; rfl, by unfold result; rw [h]⟩

theorem reference_hit {input : Input} {words : Nat → Word} {slot : Nat}
    (hit : Conn.lookup input.geometry words input.event.connection = slot) (present : slot ≠ 0) :
    reference input words = some ⟨slot + inflightField,
      subtract (words (slot + inflightField)) input.event.count⟩ := by
  simp [reference, hit, present]

theorem reference_frame {input : Input} {words : Nat → Word} {address : Nat}
    (untouched : ∀ update, reference input words = some update → address ≠ update.address) :
    result input words address = words address := by
  unfold result
  split
  · rfl
  · rename_i update hit
    simp only [if_neg (untouched update hit)]

theorem update_slot {input : Input} {words : Nat → Word} {change : Change}
    (changed : reference input words = some change) {extent : Nat}
    (geometry : Conn.Valid extent input.geometry) :
    ∃ index < input.geometry.count, change.address = input.geometry.start + index * Conn.stride + inflightField ∧
      change.address % 8 = 0 ∧ change.address + 8 ≤ extent := by
  let index := input.event.connection.toNat % 2^32
  let offset := input.geometry.start + index * Conn.stride
  let live : Prop :=
    (words offset).toNat % 2^32 = input.event.connection.toNat / 2^32 ∧ (words offset).toNat / 2^32 ≠ 0
  have law : Conn.lookup input.geometry words input.event.connection =
      if index < input.geometry.count then (if live then offset else 0) else 0 := rfl
  by_cases bound : index < input.geometry.count
  · by_cases present : live
    · have start := geometry.startAfterHeader
      have positive : offset ≠ 0 := by unfold offset; omega
      simp only [reference, law, if_pos bound, if_pos present, if_neg positive,
        Option.some.injEq] at changed
      subst change
      refine ⟨index, bound, rfl, ?_, ?_⟩
      · have aligned := geometry.aligned
        change (input.geometry.start + index * Conn.stride + inflightField) % 8 = 0
        unfold Conn.stride inflightField
        omega
      · have capacity := geometry.inState
        change input.geometry.start + index * Conn.stride + inflightField + 8 ≤ extent
        unfold Conn.stride at capacity
        unfold Conn.stride inflightField
        omega
    · have miss : Conn.lookup input.geometry words input.event.connection = 0 := by
        rw [law, if_pos bound, if_neg present]
      rw [(reference_miss miss).1] at changed
      contradiction
  · have miss : Conn.lookup input.geometry words input.event.connection = 0 := by
      rw [law, if_neg bound]
    rw [(reference_miss miss).1] at changed
    contradiction

end Libp2p.OnSent
