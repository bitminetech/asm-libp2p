import Reference.PeerTopicAt
import Reference.TopicAt
import Std.Tactic.BVDecide

namespace Libp2p.FanoutClearTopic

abbrev Word := BitVec 64

def peerCountField : Nat := 1336
def fanoutCountField : Nat := 296
def fanoutMask : Word := 1#64 <<< 2
def status : Word := 0

def address (base : Word) (off : Nat) : Word := base + BitVec.ofNat 64 off

def member (flags : Word) : Bool := (flags &&& fanoutMask) != 0
def clear (flags : Word) : Word := flags &&& ~~~fanoutMask

structure Input where
  state : Word
  query : Word
  read : Word → Word

def Input.bytes (i : Input) : Nat := (i.read i.state).toNat
def Input.peers (i : Input) : Nat := (i.read (address i.state peerCountField)).toNat
def Input.topics (i : Input) : Nat := (i.read (address i.state PeerTopicAt.topicCountField)).toNat
def Input.topicTable (i : Input) : Nat := (i.read (address i.state TopicAt.topicOffsetField)).toNat
def Input.peerTopicTable (i : Input) : Nat := (i.read (address i.state PeerTopicAt.peerTopicOffsetField)).toNat
def Input.topic (i : Input) : Nat := (i.read i.query).toNat
def Input.topicOffset (i : Input) : Nat := (i.read (address i.query 8)).toNat
def Input.countAddress (i : Input) : Word := address i.state (i.topicOffset + fanoutCountField)
def Input.flagsOffset (i : Input) (peer : Nat) : Nat :=
  PeerTopicAt.slotOffset i.peerTopicTable i.topics peer i.topic
def Input.flagsAddress (i : Input) (peer : Nat) : Word := address i.state (i.flagsOffset peer)
def Input.flags (i : Input) (peer : Nat) : Word := i.read (i.flagsAddress peer)

def Input.members (i : Input) : Nat → Nat
  | 0 => 0
  | n + 1 => i.members n + if member (i.flags n) then 1 else 0

def Input.remaining (i : Input) (processed : Nat) : Nat := i.members i.peers - i.members processed

def Input.updates (i : Input) : Nat → List (Word × Word)
  | 0 => []
  | n + 1 =>
    if member (i.flags n) then
      i.updates n ++ [(i.flagsAddress n, clear (i.flags n)),
        (i.countAddress, BitVec.ofNat 64 (i.remaining (n + 1)))]
    else i.updates n

structure Input.Geometry (i : Input) : Prop where
  stateAligned : i.state.toNat % 8 = 0
  queryAligned : i.query.toNat % 8 = 0
  stateSpan : i.state.toNat + i.bytes ≤ 2^64
  querySpan : i.query.toNat + 16 ≤ 2^64
  topicLayout : TopicAt.Layout i.bytes i.topicTable i.topics
  peerTopicLayout : PeerTopicAt.Layout i.bytes i.peerTopicTable i.peers i.topics
  topicValid : i.topic < i.topics
  topicMatches : i.topicOffset = TopicAt.slotOffset i.topicTable i.topic
  tablesDisjoint :
    i.topicTable + i.topics * TopicAt.topicStride ≤ i.peerTopicTable ∨
    i.peerTopicTable + (i.peers * i.topics) * PeerTopicAt.recordSize ≤ i.topicTable
  countCorrect : (i.read i.countAddress).toNat = i.members i.peers

theorem membersBound (i : Input) (n : Nat) : i.members n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold Input.members
    split <;> omega

theorem membersMonotonic (i : Input) {k n : Nat} (h : k ≤ n) : i.members k ≤ i.members n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans ih (by rw [Input.members]; exact Nat.le_add_right _ _)

theorem remainingStep {i : Input} {n : Nat} (inBounds : n < i.peers) :
    i.remaining n = i.remaining (n + 1) + if member (i.flags n) then 1 else 0 := by
  have safe := membersMonotonic i (show n + 1 ≤ i.peers by omega)
  unfold Input.remaining
  rw [Input.members] at safe ⊢
  cases hit : member (i.flags n) <;> simp [hit] at safe ⊢ <;> omega

theorem remainingDone (i : Input) : i.remaining i.peers = 0 := Nat.sub_self _

theorem initialCount {i : Input} (g : i.Geometry) :
    i.read i.countAddress = BitVec.ofNat 64 (i.remaining 0) := by
  rw [Input.remaining, Input.members, Nat.sub_zero, ← g.countCorrect, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem flagsFits {i : Input} (g : i.Geometry) {peer : Nat} (inside : peer < i.peers) :
    i.flagsOffset peer + 8 ≤ i.bytes := by
  have fit := PeerTopicAt.recordFits g.peerTopicLayout inside g.topicValid
  change i.flagsOffset peer + PeerTopicAt.recordSize ≤ i.bytes at fit
  unfold PeerTopicAt.recordSize at fit
  omega

theorem countFits {i : Input} (g : i.Geometry) :
    i.topicOffset + fanoutCountField + 8 ≤ i.bytes := by
  have fit := TopicAt.recordFits g.topicLayout g.topicValid
  rw [← g.topicMatches] at fit
  unfold TopicAt.topicStride at fit
  unfold fanoutCountField
  omega

theorem distinctRows {i : Input} (g : i.Geometry) {left right : Nat}
    (leftFirst : left < right) :
    i.flagsOffset left + 8 ≤ i.flagsOffset right := by
  have positive : 1 ≤ i.topics := by have := g.topicValid; omega
  have next := Nat.mul_le_mul_right i.topics (Nat.succ_le_of_lt leftFirst)
  rw [Nat.succ_mul] at next
  unfold Input.flagsOffset PeerTopicAt.slotOffset PeerTopicAt.recordSize
  omega

theorem countOutsideRow {i : Input} (g : i.Geometry) {peer : Nat} (inside : peer < i.peers) :
    i.topicOffset + fanoutCountField + 8 ≤ i.flagsOffset peer ∨
    i.flagsOffset peer + 8 ≤ i.topicOffset + fanoutCountField := by
  have topicLocal : TopicAt.slotOffset i.topicTable i.topic + TopicAt.topicStride ≤
      i.topicTable + i.topics * TopicAt.topicStride := by
    have h := Nat.mul_le_mul_right TopicAt.topicStride (Nat.succ_le_of_lt g.topicValid)
    rw [Nat.succ_mul] at h
    unfold TopicAt.slotOffset
    omega
  have peerLocal : i.flagsOffset peer + PeerTopicAt.recordSize ≤
      i.peerTopicTable + (i.peers * i.topics) * PeerTopicAt.recordSize := by
    have h := PeerTopicAt.indexFits inside g.topicValid
    unfold Input.flagsOffset PeerTopicAt.slotOffset PeerTopicAt.recordSize
    omega
  have topicStart : i.topicTable ≤ i.topicOffset := by rw [g.topicMatches]; unfold TopicAt.slotOffset; omega
  have peerStart : i.peerTopicTable ≤ i.flagsOffset peer := by unfold Input.flagsOffset PeerTopicAt.slotOffset; omega
  rw [← g.topicMatches] at topicLocal
  unfold TopicAt.topicStride at topicLocal
  unfold PeerTopicAt.recordSize at peerLocal
  unfold fanoutCountField
  have tables := g.tablesDisjoint
  unfold TopicAt.topicStride PeerTopicAt.recordSize at tables
  rcases tables with left | right
  · exact .inl (by omega)
  · exact .inr (by omega)

theorem clearMask (flags : Word) : clear flags = flags &&& 0xfffffffffffffffb#64 := rfl

theorem memberCleared (flags : Word) : member (clear flags) = false := by
  unfold member clear fanoutMask
  bv_decide


theorem clearOtherBits (flags : Word) :
    clear flags &&& ~~~fanoutMask = flags &&& ~~~fanoutMask := by
  unfold clear fanoutMask
  bv_decide

theorem remainingDecrement {i : Input} {n : Nat} (bound : n < i.peers)
    (hit : member (i.flags n) = true) :
    BitVec.ofNat 64 (i.remaining n) - 1 = BitVec.ofNat 64 (i.remaining (n + 1)) := by
  rw [remainingStep bound, hit]
  change BitVec.ofNat 64 (i.remaining (n + 1) + 1) - 1 = _
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ 1#64

theorem intendedWrite {i : Input} {n : Nat} {write : Word × Word}
    (chosen : write ∈ i.updates n) :
    (write.1 = i.countAddress ∧ ∃ step, step < n ∧
      member (i.flags step) = true ∧ write.2 = BitVec.ofNat 64 (i.remaining (step + 1))) ∨
    (∃ step, step < n ∧ member (i.flags step) = true ∧
      write = (i.flagsAddress step, clear (i.flags step))) := by
  induction n with
  | zero => simp [Input.updates] at chosen
  | succ n ih =>
    cases hit : member (i.flags n) with
    | false =>
      simp only [Input.updates, hit, Bool.false_eq_true, if_false] at chosen
      rcases ih chosen with ⟨count, step, h, mem, val⟩ | ⟨step, h, mem, val⟩
      · exact .inl ⟨count, step, by omega, mem, val⟩
      · exact .inr ⟨step, by omega, mem, val⟩
    | true =>
      simp only [Input.updates, hit, if_true, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at chosen
      rcases chosen with prior | rfl | rfl
      · rcases ih prior with ⟨count, step, h, mem, val⟩ | ⟨step, h, mem, val⟩
        · exact .inl ⟨count, step, by omega, mem, val⟩
        · exact .inr ⟨step, by omega, mem, val⟩
      · exact .inr ⟨n, by omega, hit, rfl⟩
      · exact .inl ⟨rfl, n, by omega, hit, rfl⟩

end Libp2p.FanoutClearTopic
