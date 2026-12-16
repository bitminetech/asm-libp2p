import Requirements.YamuxStream
import Proofs.StreamNewReference

namespace Libp2p.YamuxStream
variable {q : Request}

theorem side0 (v : Valid q) : MuxFind.Valid (query q 0) :=
  ⟨v.lookup.geometry,.inl rfl,v.lookup.bounded,v.lookup.unique⟩

theorem firstHit (v : Valid q) (ord : q.side ≠ 0) (hit : lookup q q.side ≠ 0) :
    decideFrame q = .existing (lookup q q.side) := by
  have side := v.first.resolve_left ord
  rw [side] at hit
  rw [decideFrame,if_neg ord,side]
  simp only [if_neg hit]

theorem secondTry (v : Valid q) (ord : q.side ≠ 0) (miss : lookup q q.side = 0) :
    decideFrame q = .existing (lookup q 0) := by
  rw [v.first.resolve_left ord] at miss
  rw [decideFrame,if_neg ord]
  simp only [if_pos miss]

theorem parity (q : Request) :
    peerID q = true ↔ (q.flags ^^^ q.stream.wire) &&& 1#64 ≠ 0#64 := by
  simp only [peerID,bne_iff_ne]
  have dist (x y z : Word) : (x ^^^ y) &&& z = (x &&& z) ^^^ (y &&& z) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and]
    cases z.getLsbD i <;> simp
  unfold Ne
  rw [dist,BitVec.xor_eq_zero_iff]
  exact ne_comm

theorem duplicate (syn : q.side = 0) (hit : lookup q q.side ≠ 0) :
    decideFrame q = .protocolError := by
  rw [syn] at hit
  rw [decideFrame,if_pos syn,if_pos (by simp only [Bool.or_eq_true,bne_iff_ne]; exact .inr hit)]

theorem wrong (syn : q.side = 0) (bad : (q.flags ^^^ q.stream.wire) &&& 1#64 = 0#64) :
    decideFrame q = .protocolError := by
  have h : peerID q ≠ true := fun eq => (parity q).mp eq bad
  simp [decideFrame,syn,Bool.eq_false_iff.mpr h]

theorem eligible (syn : q.side = 0) (miss : lookup q q.side = 0)
    (ok : (q.flags ^^^ q.stream.wire) &&& 1#64 ≠ 0#64) :
    decideFrame q = if 256 ≤ q.backlog.toNat ∨ StreamNew.slot q.stream = 0 then
        .reset else .opened (StreamNew.slot q.stream) := by
  rw [syn] at miss
  rw [decideFrame,if_pos syn,miss,(parity q).mpr ok]
  simp

end Libp2p.YamuxStream
