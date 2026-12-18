import Requirements.MplexEmitPrefix

namespace Libp2p.MplexEmit

theorem digitsBound (v : Word) (fuel : Nat) : (digits v fuel).length ≤ fuel := by
  induction fuel generalizing v with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    rw [digits, List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.zero_le _
    · exact ih _

theorem nameBound (q : Request) : (name q).length ≤ 20 := by
  simpa [name] using digitsBound q.id 20

open EthLib.Networking.Encoding.Varint in
private theorem smallVarint (v : UInt64) (small : v.toNat ≤ 65535) :
    (VarintPut.reference v).length ≤ 3 := by
  change (encodeAux v.toNat 10).length ≤ 3
  rw [encodeAux]
  split
  · simp
  rw [List.length_cons,encodeAux]
  split
  · simp
  have last : v.toNat / groupSize / groupSize < groupSize := by
    change v.toNat / 128 / 128 < 128
    omega
  rw [List.length_cons,encodeAux,if_pos last]
  simp

theorem headerBound (q : Request) (a : Header) (small : a.length.toNat ≤ 65535) :
    2 ≤ (Header.bytes q a).length ∧ (Header.bytes q a).length ≤ 13 := by
  have k := VarintPut.reference_length_le (UInt64.ofBitVec (key q a))
  have n := smallVarint (UInt64.ofBitVec a.length) small
  have kp := List.length_pos_iff.mpr (VarintPut.reference_nonempty (UInt64.ofBitVec (key q a)))
  have np := List.length_pos_iff.mpr (VarintPut.reference_nonempty (UInt64.ofBitVec a.length))
  simp only [Header.bytes,MplexHeader.wire,List.length_map,List.length_append]
  omega

theorem headerSize (q : Request) (a : Header) (small : a.length.toNat ≤ 65535) :
    (Header.size q a).toNat = (Header.bytes q a).length := by
  have := headerBound q a small
  rw [Header.size,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem openSize (q : Request) :
    (Header.size q (openHeader q)).toNat + (word (name q).length).toNat ≤ 33 := by
  have length : (word (name q).length).toNat ≤ 20 :=
    Nat.le_trans (Nat.mod_le _ _) (nameBound q)
  have small : (openHeader q).length.toNat ≤ 65535 := Nat.le_trans length (by decide)
  rw [headerSize q _ small]
  have := headerBound q _ small
  omega

theorem countEq (q : Request) (s : Cursor) (h : Chunk) :
    ChunkTake.count (take q s h) = amount q s h := by
  change (if h.length-h.sent < amount q s h then h.length-h.sent else amount q s h) = _
  unfold amount
  dsimp only
  split <;> simp_all

theorem amountBound (q : Request) (s : Cursor) (h : Chunk) (fits : ¬s.room q < 17) :
    (amount q s h).toNat + 16 ≤ (s.room q).toNat := by
  have enough : 17 ≤ (s.room q).toNat := Nat.le_of_not_lt fits
  have ok : (16 : Word) ≤ s.room q := by change 16 ≤ (s.room q).toNat; omega
  have sub := BitVec.toNat_sub_of_le ok
  change (s.room q-16).toNat = (s.room q).toNat - 16 at sub
  simp only [amount,BitVec.lt_def]
  split <;> omega

theorem lessRoom (q : Request) (s : Cursor) (h : Chunk) (xs : List Chunk)
    (small : (s.room q).toNat ≤ 65535) (fits : ¬s.room q < 17) :
    ((afterWrite q s h xs).room q).toNat + 2 ≤ (s.room q).toNat := by
  have n := amountBound q s h fits
  have lim : (dataHeader q s h).length.toNat ≤ 65535 := by
    change (amount q s h).toNat ≤ 65535
    omega
  have bounds := headerBound q _ lim
  have len := headerSize q _ lim
  let k := Header.size q (dataHeader q s h)
  have enough : k ≤ s.room q := by rw [BitVec.le_def]; unfold k; omega
  have count : amount q s h ≤ s.room q - k := by
    rw [BitVec.le_def,BitVec.toNat_sub_of_le enough]
    unfold k
    omega
  have sub : (afterWrite q s h xs).room q = s.room q - k - amount q s h := by
    change q.capacity - (s.used + k + ChunkTake.count (take q s h)) = q.capacity - s.used - k - _
    rw [countEq]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [sub,BitVec.toNat_sub_of_le count,BitVec.toNat_sub_of_le enough]
  unfold k
  omega

end Libp2p.MplexEmit
