import Reference.QuicEmit

namespace Libp2p.QuicEmit

theorem alignedMask (x : Word) :
    x &&& 0xfffffffffffffff8#64 = (x >>> 3) <<< 3 := by
  rw [show 0xfffffffffffffff8#64 = BitVec.allOnes 64 <<< 3 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ushiftRight]
  by_cases h : j < 3
  · simp [h]
  · simp [hj,h,show 3 + (j - 3) = j by omega,show j - 3 < 64 by omega]


theorem least_nat (a b : Word) : (least a b).toNat = min a.toNat b.toNat := by
  unfold least
  split <;> rename_i h <;> rw [BitVec.le_def] at h <;> omega

theorem room_nat {s : Cursor} (valid : QRoom.EventListCapacity s.header) :
    s.room.toNat = s.header.size.toNat - 24 - s.header.count.toNat := by
  have fixed : s.header.offset.toNat = 24 := valid.1
  have lt := s.header.size.isLt
  simp only [Cursor.room,QRoom.reference,ShellRoom.reference,BitVec.toNat_ofNat,fixed]
  exact Nat.mod_eq_of_lt (by omega)

theorem amount_bounds (q : Request) (s : Cursor) (h : Chunk) :
    (amount q s h).toNat ≤ 16384 ∧ amount q s h ≤ h.length - h.sent ∧
    amount q s h ≤ q.window - s.flight ∧ amount q s h ≤ s.room - 40 := by
  have k : (16384#64).toNat = 16384 := rfl
  simp only [amount,available,BitVec.le_def,least_nat]
  rw [show (16384 : Word).toNat = 16384 from k]
  omega

theorem consumed (q : Request) (s : Cursor) (h : Chunk) :
    ChunkTake.count (take q s h) = amount q s h := by
  have le := (amount_bounds q s h).2.1
  simp only [ChunkTake.count,ChunkTake.remaining,take]
  rw [if_neg (by rw [BitVec.lt_def]; rw [BitVec.le_def] at le; omega)]

theorem rounded (q : Request) (s : Cursor) (h : Chunk) :
    (writing q s h).request.size.toNat = ((amount q s h).toNat+39)/8*8 := by
  have le := (amount_bounds q s h).1
  change ((amount q s h + 39) &&& 0xfffffffffffffff8#64).toNat = _
  rw [alignedMask]
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_add,show (39 : Word).toNat = 39 by rfl]
  omega

theorem write_valid (q : Request) (s : Cursor) (h : Chunk) :
    (writing q s h).request.Valid := by
  have eq := rounded q s h
  have k : (writing q s h).request.kind.toNat = 4 := rfl
  unfold QEvent.Request.Valid
  omega

theorem write_fits (q : Request) (s : Cursor) (h : Chunk)
    (valid : QRoom.EventListCapacity s.header) (room : ¬s.room ≤ 40) :
    (writing q s h).enough := by
  have le := (amount_bounds q s h).2.2.2
  rw [BitVec.le_def] at le room
  rw [show (40 : Word).toNat = 40 by rfl] at room
  have sub : (s.room - 40).toNat = s.room.toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,show (40 : Word).toNat = 40 by rfl]; omega)]
    rfl
  have r := room_nat valid
  have eq := rounded q s h
  change (writing q s h).request.size.toNat ≤ s.header.size.toNat - 24 - s.header.count.toNat
  omega

theorem bumped (s : Cursor) (n : Word) (valid : QRoom.EventListCapacity s.header)
    (fit : n.toNat ≤ s.header.size.toNat - 24 - s.header.count.toNat)
    (aligned : n.toNat % 8 = 0) :
    QRoom.EventListCapacity (bump s n).header ∧
    (bump s n).room.toNat + n.toNat = s.room.toNat := by
  have bound := s.header.size.isLt
  have cap : 24 + s.header.count.toNat ≤ s.header.size.toNat := valid.2.1
  have used := valid.2.2
  have inc : (bump s n).header.count.toNat = s.header.count.toNat + n.toNat := by
    simp only [bump,BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have v : QRoom.EventListCapacity (bump s n).header := by
    refine ⟨valid.1, ?_, ?_⟩
    · change 24 + (bump s n).header.count.toNat ≤ s.header.size.toNat
      omega
    · omega
  refine ⟨v,?_⟩
  rw [room_nat v,room_nat valid,inc]
  change s.header.size.toNat - 24 - _ + _ = _
  omega

theorem progress {q : Request} {s : Cursor} {h : Chunk} {rest : List Chunk} {fuel : Nat}
    (valid : QRoom.EventListCapacity s.header) (fuelOk : s.room.toNat / 32 < fuel+1)
    (room : ¬s.room ≤ 40) :
    QRoom.EventListCapacity (afterWrite q s h rest).header ∧
    (afterWrite q s h rest).room.toNat / 32 < fuel := by
  have fit := write_fits q s h valid room
  have eq := rounded q s h
  have step := bumped s (writing q s h).request.size valid fit (write_valid q s h).2.2.2
  refine ⟨step.1,?_⟩
  change (bump s (writing q s h).request.size).room.toNat / 32 < fuel
  omega

end Libp2p.QuicEmit
