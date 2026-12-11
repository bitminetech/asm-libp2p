import Reference.TopicAt

namespace Libp2p.Params

open Libp2p.TopicAt

abbrev Word := BitVec 64

def usedField : Nat := 0
def flagsField : Nat := 8
def scoringField : Nat := 920
def paramsField : Nat := 320
def paramsSize : Nat := 136

abbrev active (used flags scoring : Word) : Prop :=
  used ≠ 0 ∧ flags &&& 2 ≠ 0 ∧ scoring ≠ 0

def paramsOffset (start index : Nat) : Nat :=
  slotOffset start index + paramsField

def result (start index used flags scoring : Word) : Word :=
  if active used flags scoring then BitVec.ofNat 64 (paramsOffset start.toNat index.toNat) else 0

theorem fieldsFit {extent start count index : Nat}
    (layout : Layout extent start count) (valid : index < count) :
    slotOffset start index + usedField + 8 ≤ extent ∧
    slotOffset start index + flagsField + 8 ≤ extent ∧ scoringField + 8 ≤ extent := by
  have record := recordFits layout valid
  have header := layout.offsetAfterHeader
  have fits := layout.tableFits
  unfold usedField flagsField scoringField
  unfold topicStride at record
  unfold stateHeaderSize at header
  omega

theorem paramsBounds {extent start count index : Nat}
    (layout : Layout extent start count) (valid : index < count) :
    0 < paramsOffset start index ∧ paramsOffset start index + paramsSize ≤ extent ∧
    paramsOffset start index % 8 = 0 := by
  have record := recordFits layout valid
  have align := TopicAt.aligned layout index
  unfold paramsOffset paramsField paramsSize
  unfold topicStride at record
  omega

theorem scalarParams (start index : Word) :
    start + index * 456 + 320 = BitVec.ofNat 64 (paramsOffset start.toNat index.toNat) := by
  rw [show (456 : Word) = BitVec.ofNat 64 topicStride from rfl, TopicAt.scalarOffset]
  unfold paramsOffset
  rw [BitVec.ofNat_add]
  rfl

theorem guardSelect (start index used flags scoring : Word) :
    (if scoring = 0 then 0 else if flags &&& 2 = 0 then 0 else if used = 0 then 0
      else start + index * 456 + 320) = result start index used flags scoring := by
  rw [scalarParams]
  unfold result active
  by_cases hu : used = 0#64 <;> by_cases hf : flags &&& 2#64 = 0#64 <;> by_cases hs : scoring = 0#64 <;>
    simp [hu, hf, hs]

end Libp2p.Params
