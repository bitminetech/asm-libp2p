import Proofs.ChunkTakeFields
import Proofs.MplexEmitCompose
import Proofs.MplexEmitMove
import Requirements.MplexEmitBoundary

namespace Libp2p.MplexEmit

variable {q : Request} {s : Cursor} {h : Chunk} {xs : List Chunk}

theorem streamField (v : Ready q s) (i : Nat) (al : i%8 = 0) (hi : i+8 ≤ 368) :
    Fits q (q.slot+i) := by
  have := v.stream
  unfold Fits
  omega

theorem backlogField (v : Ready q s) : Fits q (q.conn+1536) := by
  have := v.conn
  unfold Fits
  omega

theorem headFacts (v : Ready q s) (eq : s.queue = h::xs) :
    s.head = h.heap.offset ∧ h.heap.offset ≠ -1 ∧
    Fits q (h.heap.offset.toNat+8) ∧ Fits q (h.heap.offset.toNat+16) := by
  obtain ⟨ne,cap,_,val⟩ := v.queue h xs eq
  have data : h.heap.offset.toNat+24 ≤ h.heap.extent ∧ h.heap.offset.toNat % 8 = 0 :=
    (ChunkTake.offsetFacts val).2
  have := v.capacity
  exact ⟨by simp [Cursor.head,eq],ne,by unfold Fits; omega,by unfold Fits; omega⟩

theorem fitsSpace (v : Ready q s) :
    (s.pos q).toNat + (s.room q).toNat ≤ span q := by
  unfold Cursor.room Cursor.pos span
  rw [BitVec.toNat_add,BitVec.toNat_sub_of_le v.capacity]
  have := Nat.mod_le (q.skip.toNat + s.used.toNat) (2^64)
  have cap := BitVec.le_def.mp v.capacity
  omega

theorem dataFits (v : Ready q s) (h : Chunk) (space : ¬s.room q < 17) :
    (s.pos q).toNat + (Header.bytes q (dataHeader q s h)).length +
      (ChunkTake.count (take q s h)).toNat ≤ span q := by
  have room := fitsSpace v
  have amount := amountBound q s h space
  have small : (s.room q).toNat ≤ 65535 := by
    rw [Cursor.room, BitVec.toNat_sub_of_le v.capacity]
    exact Nat.le_trans (Nat.sub_le ..) v.transport
  have len : (dataHeader q s h).length.toNat ≤ 65535 := by
    change (MplexEmit.amount q s h).toNat ≤ 65535
    omega
  have := headerBound q _ len
  rw [countEq]
  omega

theorem bodyShift {p pos size : Word} (al : p.toNat % 8 = 0) :
    (p+pos+size) &&& 7 = word ((pos+size) &&& 7).toNat := by
  simp only [word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_and]
  change (p+pos+size).toNat &&& (2^3-1) = (pos+size).toNat &&& (2^3-1)
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,BitVec.add_assoc,BitVec.toNat_add]
  omega

end Libp2p.MplexEmit
