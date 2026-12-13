import Reference.PartialFlags
import Reference.TopicAt

namespace Libp2p.WantsPartial

abbrev Word := BitVec 64

def topicFlagsOffset : Nat := 8

def result (enabled capability subscription topicFlags : Word) : Word :=
  if enabled ≠ 0 ∧ capability.getLsbD 6 = true ∧
      subscription.getLsbD 3 = true ∧ topicFlags.getLsbD 3 = true
  then 1 else 0

def status : Word := 0

structure Input extends PartialFlags.Input where
  bytes : Nat

def Input.topicTable (i : Input) : Word :=
  i.read (PartialFlags.offset i.state TopicAt.topicOffsetField)

def Input.topicFlags (i : Input) : Word :=
  i.read (PartialFlags.offset i.state
    (TopicAt.slotOffset i.topicTable.toNat i.topic.toNat + topicFlagsOffset))

def Input.outcome (i : Input) : Word :=
  result i.enabled i.capability i.subscription i.topicFlags

structure Input.Geometry (i : Input) : Prop where
  partialFlags : i.toInput.Geometry i.bytes
  topicHeader : TopicAt.stateHeaderSize ≤ i.bytes
  topics : TopicAt.Layout i.bytes i.topicTable.toNat i.topicCount.toNat
  topicIndex : i.topic.toNat < i.topicCount.toNat

theorem flagsWithinTopic {i : Input} (geometry : i.Geometry) :
    TopicAt.slotOffset i.topicTable.toNat i.topic.toNat + topicFlagsOffset + 8 ≤ i.bytes := by
  calc
    _ = TopicAt.slotOffset i.topicTable.toNat i.topic.toNat + (topicFlagsOffset + 8) := Nat.add_assoc ..
    _ ≤ TopicAt.slotOffset i.topicTable.toNat i.topic.toNat + TopicAt.topicStride :=
      Nat.add_le_add_left (by decide) _
    _ ≤ i.bytes := TopicAt.recordFits geometry.topics geometry.topicIndex

theorem flagsAddress (i : Input) :
    PartialFlags.offset i.state (TopicAt.slotOffset i.topicTable.toNat i.topic.toNat +
      topicFlagsOffset) = i.state + (i.topicTable + i.topic * 456#64) + 8#64 := by
  rw [PartialFlags.offset, BitVec.ofNat_add, ← TopicAt.scalarOffset]
  simp [TopicAt.topicStride, topicFlagsOffset, BitVec.add_assoc]

theorem topicSupportBit (word : Word) :
    ((word >>> (3 : Nat)) &&& 1#64) = if word.getLsbD 3 then 1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro index inside
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  cases index with
  | zero =>
    change (word.getLsbD 3 && true) = _
    cases word.getLsbD 3 <;> decide
  | succ index =>
    have clear : (1#64).getLsbD (index + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    rw [clear, Bool.and_false]
    split
    · exact clear.symm
    · exact BitVec.getLsbD_zero.symm

theorem resultFromCallees (enabled capability subscription topicFlags : Word) :
    (PartialFlags.value enabled capability subscription &&&
      (topicFlags >>> (3 : Nat))) &&& 1#64 =
    result enabled capability subscription topicFlags := by
  rw [BitVec.and_assoc, topicSupportBit]
  unfold PartialFlags.value result
  change _ = if enabled ≠ 0 ∧ PartialFlags.negotiated capability = true ∧
    PartialFlags.requests subscription = true ∧ topicFlags.getLsbD 3 = true then 1 else 0
  by_cases active : enabled = 0 <;>
    cases negotiated : PartialFlags.negotiated capability <;>
    cases request : PartialFlags.requests subscription <;>
    cases support : PartialFlags.supports subscription <;>
    cases want : topicFlags.getLsbD 3 <;>
    simp_all <;> decide

theorem joinMasked (topic flags : Word) :
    (topic &&& (flags &&& 1#64)) &&& 1#64 = (flags &&& topic) &&& 1#64 := by
  calc
    _ = (flags &&& topic) &&& (1#64 &&& 1#64) := by ac_rfl
    _ = _ := by rw [BitVec.and_self]

end Libp2p.WantsPartial
