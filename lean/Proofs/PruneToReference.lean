import Requirements.PruneTo
import Proofs.GSSendPruneWords

namespace Libp2p.PruneTo

theorem outcome {q : Request} (h : Valid q) : Outcome q := by
  refine ⟨?_,?_,?_,?_,?_,GSSendPrune.outcome h.prune⟩
  · rw [h.peerSlot]
    simp [peerOffset,PeerAt.slotOffset,PeerAt.peerStride,word,BitVec.ofNat_add,
      BitVec.ofNat_mul,BitVec.add_comm]
  · rw [h.topicSlot]
    simp [topicOffset,TopicAt.slotOffset,TopicAt.topicStride,word,BitVec.ofNat_add,
      BitVec.ofNat_mul,BitVec.add_comm]
  · simp [cellOffset,PeerTopicAt.slotOffset,PeerTopicAt.recordSize,word,BitVec.ofNat_add,
      BitVec.ofNat_mul,BitVec.add_comm]
  · have add : (q.now+q.duration).toNat = q.now.toNat+q.duration.toNat := by
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt h.fits]
    simp only [deadline, BitVec.lt_def, add]
    split <;> omega
  · rw [h.seconds,seconds,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold BackoffSecs.seconds
    have := q.duration.isLt
    omega

end Libp2p.PruneTo
