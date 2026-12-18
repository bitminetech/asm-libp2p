import Requirements.OnOpenStream
import Proofs.HeapAllocWords

namespace Libp2p.OnOpenStream
variable {q : Request}

theorem countWord (v : Valid q) : (word q.count).toNat = q.count := by
  have := v.count
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q.count < 2^64 by omega)]

theorem bytesWord (v : Valid q) : (word (bytes q)).toNat = bytes q := by
  have := v.count
  unfold bytes
  exact HeapAlloc.exactWord (by omega)

theorem peerRead (f : Nat → Word)
    (h : ∀ i, i < q.peers.count → f (q.peers.start+i*184) = q.headers (q.peers.start+i*184)) :
    word (Peer.lookup q.peers f q.handle) = peer q := by
  simp only [peer,Peer.lookup,Peer.stride]
  split
  · rw [h _ ‹_›]
  · rfl

theorem peerRange (v : Valid q) (nz : peer q ≠ 0) :
    (peer q).toNat % 8 = 0 ∧ (peer q).toNat + 184 ≤ q.extent := by
  have a := v.peers.aligned
  have b := v.peers.inState
  have c := v.peers.extentFits
  unfold Peer.stride at b
  simp only [peer,Peer.lookup,Peer.stride] at nz ⊢
  split <;> simp_all only [↓reduceIte] <;> try contradiction
  split <;> simp_all only [↓reduceIte] <;> try contradiction
  simp only [word,BitVec.toNat_ofNat]
  omega

theorem connRange (v : Valid q) (nz : peer q ≠ 0) :
    (conn q).toNat % 8 = 0 ∧ (conn q).toNat + 1680 ≤ q.extent := by
  obtain ⟨a,_,b⟩ := v.connections nz
  have c := v.peers.extentFits
  simp only [conn,StreamOpen.conn,StreamOpen.create,StreamNew.conn,StreamNew.word,BitVec.toNat_ofNat]
  omega

theorem correct (v : Valid q) (h : selected q → StreamOpen.Correct q.stream) : Correct q := by
  refine ⟨fun a => HeapAlloc.outcome (v.heap a),?_,?_⟩
  · intro a
    obtain ⟨size,tgt,_,list,n⟩ := v.app a
    refine ⟨h a,a.2,?_⟩
    rcases (v.stream a).target with g|app
    · have := g.1.symm.trans tgt
      contradiction
    · have limit := app.2.2.2
      rw [size,list,n,countWord v] at limit
      simpa only [bytes,Nat.mul_comm] using limit
  · intro _ fit
    have full : 32 ≤ q.capacity - (q.offset + q.used) := fit
    have aligned : q.used%8 = 0 := v.actions.whole
    omega

end Libp2p.OnOpenStream
