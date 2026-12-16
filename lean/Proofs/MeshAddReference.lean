import Requirements.MeshAdd
import Proofs.GSSendGraftWords

namespace Libp2p.MeshAdd

theorem outcome {q : Request} (h : Valid q) : Outcome q := by
  refine ⟨?_,?_,?_,?_,GSSendGraft.outcome h.graft⟩
  · rw [h.peerSlot]
    simp [peerOffset,PeerAt.slotOffset,PeerAt.peerStride,word,BitVec.ofNat_add,
      BitVec.ofNat_mul,BitVec.add_comm]
  · rw [h.topicSlot]
    simp [topicOffset,TopicAt.slotOffset,TopicAt.topicStride,word,BitVec.ofNat_add,
      BitVec.ofNat_mul,BitVec.add_comm]
  · simp [cellOffset,PeerTopicAt.slotOffset,PeerTopicAt.recordSize,word,BitVec.ofNat_add,
      BitVec.ofNat_mul,BitVec.add_comm]
  have max : q.peers ≤ 65535 := h.matrix.peersBound
  have small := h.count
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
  · rfl
  change q.mesh.toNat + 1 < 2^64
  omega

end Libp2p.MeshAdd
