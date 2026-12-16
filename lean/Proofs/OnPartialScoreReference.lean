import Reference.ScoreValid
import Requirements.OnPartialScore

namespace Libp2p.OnPartialScore

theorem peerNat (q : Request) : (peer q).toNat = index q := by
  unfold peer index Slot.Handle.index
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem peerWord (q : Request) : peer q = word (index q) := by
  unfold word
  rw [← peerNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem countWord {q : Request} (v : Valid q) :
    (peer q < word q.peers.count) ↔ index q < q.peers.count := by
  rw [BitVec.lt_def, peerNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := v.peers.countLimit; omega)]

theorem liveIff (q : Request) : live q ↔
    Slot.Header.generation (q.header (row q)) = Slot.Handle.generation q.handle ∧
      Slot.Header.live (q.header (row q)) = Peer.connected.toNat := by
  unfold live Slot.Header.generation Slot.Handle.generation Slot.Header.live expected
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change _ = (_ + 4294967296) % 2^64 ↔ _ ∧ _ = 1
  have := q.handle.isLt
  omega

theorem connectedIff {q : Request} (v : Valid q) :
    connected q ↔ index q < q.peers.count ∧ live q := by
  have nz : row q ≠ 0 := by
    have := v.peers.startAfterHeader
    unfold row
    omega
  unfold connected Peer.lookup
  rw [liveIff]
  change (if index q < q.peers.count then
      if Slot.Header.generation (q.header (row q)) = Slot.Handle.generation q.handle ∧
        Slot.Header.live (q.header (row q)) = Peer.connected.toNat then row q else 0
    else 0) ≠ 0 ↔ _
  split
  · rename_i h
    split <;> simp_all
  · rename_i h
    simp [h]

private theorem lookupBound (k : TopicFind.Request) (i : Nat) (xs : List TopicFind.Entry)
    (h : TopicFind.lookup k i xs ≠ TopicFind.sentinel) :
    (TopicFind.lookup k i xs).toNat < i + xs.length := by
  induction xs generalizing i with
  | nil => exact (h rfl).elim
  | cons e es ih =>
    simp only [TopicFind.lookup,List.length_cons] at h ⊢
    split at h
    · rename_i eq
      rw [if_pos eq,BitVec.toNat_ofNat]
      have := Nat.mod_le i (2^64)
      omega
    · rename_i ne
      rw [if_neg ne]
      have := ih _ h
      omega

theorem topicBound {q : Request} (h : found q) : (topic q).toNat < q.key.entries.length := by
  simpa [Nat.zero_add] using lookupBound q.key 0 q.key.entries h

theorem validScores {q : Request} (v : Valid q) (h : connected q) (f : found q) :
    ScoreDelivery.Valid (delivery q) ∧ ScoreInvalid.Valid (reject q) := by
  have peerOk := ((connectedIff v).mp h).1
  exact ⟨⟨v.key.extent,v.topics,v.matrix,v.separate,Or.inr rfl,peerOk,topicBound f⟩,
    ⟨v.key.extent,v.topics,v.matrix,v.separate,peerOk,topicBound f⟩⟩

/-- Accepting a partial message selects exactly the first charge of a singleton
    validation list. The validation loop's cursor and credit stores are private. -/
theorem singleton (q : Request) {M : Type} (profile : Profile) (p input cursor : Word)
    (write : M → Word → Word → M) (enter : M → M) (m : M) :
    let cfg : ScoreValid.Config :=
      ⟨q.key.extent,q.key.entries.length,q.peers.count,q.key.table,q.matrix,
        (topic q).toNat,q.scoring,q.used,q.flags⟩
    let row : ScoreValid.Delivery :=
      ⟨index q,1,q.membership,q.firstCount,q.firstCap,q.meshCount,q.meshCap⟩
    ScoreValid.reference profile cfg write p input enter cursor [row] m =
      write (ScoreDelivery.reference profile write p (delivery q)
        (enter (ScoreValid.prepare write input cursor row [] m))) (input+16) 0 := by
  rfl

end Libp2p.OnPartialScore
