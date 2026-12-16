import Requirements.ScoreDuplicate

namespace Libp2p.ScoreDuplicate

theorem Valid.deliver {q : Request} (h : Valid q) : ScoreDelivery.Valid (delivery q) :=
  ⟨h.bounds,h.table,h.grid,h.disjoint,.inl rfl,h.peer,h.topic⟩

theorem Valid.invalid {q : Request} (h : Valid q) : ScoreInvalid.Valid (reject q) :=
  ⟨h.bounds,h.table,h.grid,h.disjoint,h.peer,h.topic⟩

theorem topicBits {q : Request} (h : Valid q) :
    (packed q <<< 32) >>> 32 = word q.topic := by
  have := h.topicFits
  apply BitVec.eq_of_toNat_eq
  simp only [packed,word,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem countFits {q : Request} (h : Valid q) : (count q).toNat = q.entries.length :=
  Nat.mod_eq_of_lt (by have := h.capacity; omega)

theorem increment (q : Request) :
    packed q + 0x100000000 = word (q.topic + (q.entries.length + 1)*2^32) := by
  simp [packed,word,Nat.add_mul,BitVec.ofNat_add,BitVec.add_assoc]

theorem topicLocation (p : Word) (q : Request) :
    topicAddr p q = p + word (q.start + q.topic * 456) := by
  unfold topicAddr word
  rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm (BitVec.ofNat 64 q.start)]
  rfl

theorem slotLocation {q : Request} (p : Word) :
    slot p q = p + word (q.seen + q.entries.length * 2 + 72) := by
  simp only [slot,seenAddr,count,word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem slotFits {q : Request} (h : Valid q) (free : q.entries.length < 12) :
    (q.seen + q.entries.length*2 + 72) % 2 = 0 ∧
    q.seen + q.entries.length*2 + 72 + 2 ≤ q.extent := by
  have := h.seenAligned
  have := h.seenExtent
  omega

theorem fresh {q : Request} : record q ↔
    q.status = 0 ∧ word q.peer ∉ q.entries.map (BitVec.zeroExtend 64) ∧ q.entries.length < 12 := by
  simp [record,member,SeenDelivered.membership]

end Libp2p.ScoreDuplicate
