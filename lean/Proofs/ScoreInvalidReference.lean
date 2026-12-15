import Requirements.ScoreInvalid

namespace Libp2p.ScoreInvalid

theorem outcome (q : Request) : Outcome q := by
  unfold Outcome active Params.active enabled occupied configured
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

theorem topicEq (p : Word) (q : Request) :
    topicSlot p q = p + word (TopicAt.slotOffset q.start q.topic) := by
  simp [topicSlot,word,TopicAt.slotOffset,TopicAt.topicStride,BitVec.ofNat_mul,BitVec.ofNat_add,BitVec.add_comm]

theorem cellEq (p : Word) (q : Request) :
    cell p q = p + word (PeerTopicAt.slotOffset q.matrix q.topics q.peer q.topic + 48) := by
  unfold cell PeerTopicAt.slotOffset PeerTopicAt.recordSize word
  rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_add,BitVec.ofNat_mul,
    BitVec.add_comm (BitVec.ofNat 64 q.matrix)]
  simp [BitVec.add_assoc]

theorem inside {q : Request} (v : Valid q) :
    PeerTopicAt.slotOffset q.matrix q.topics q.peer q.topic + 48 + 8 ≤ q.size := by
  have h := PeerTopicAt.recordFits v.grid v.peer v.topic
  unfold PeerTopicAt.recordSize at h
  omega

theorem flag1 (a : Word) : ((a &&& 2#64) ≠ 0#64) ↔ a.getLsbD 1 = true := by
  have mask : a &&& 2#64 = if a.getLsbD 1 then 2#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 1
    · subst i
      cases a.getLsbD 1 <;> decide
    · have no : (2#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (2 : Nat).testBit i = false
        have yes : (2 : Nat) = 2^1 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 1
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 1 <;> decide

end Libp2p.ScoreInvalid
