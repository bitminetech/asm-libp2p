import Requirements.QuicStreamReset
import Proofs.StreamKillReference

namespace Libp2p.QuicStreamReset

theorem outcome {q : Request} (v : Valid q) : Outcome q := by
  refine ⟨?_,?_,fun h => ⟨v.reason h,StreamKill.outcome (v.release h)⟩⟩
  · intro l h
    rw [l.result_eq_offset,matched,h.key,h.count,h.index,h.live,h.id,h.handle,
      BitVec.lt_def,l.keyBound,BitVec.lt_def,l.countWord]
    have live : word l.live.toNat ≠ 0 ↔ l.live ≠ 0 := by
      simp only [ne_eq,← BitVec.toNat_inj,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show l.live.toNat < 2^64 by omega)]
      rfl
    rw [live,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show l.index.toNat < 2^64 by omega)]
  · intro M write p m
    have head := v.capacity.2.1
    unfold QRoom.headerBytes at head
    have room : space q < 56 ↔ ¬q.event.fits := by
      unfold space used QReset.Input.fits QReset.size QRoom.headerBytes
      bv_omega
    unfold notify QReset.reference
    by_cases fits : q.event.fits
    · rw [if_neg (mt room.mp (fun nf => nf fits)), if_pos fits]
      have plus : word (q.event.header.count.toNat+32) = used q+32 := by
        rw [word,BitVec.ofNat_add,BitVec.ofNat_toNat]; rfl
      have loc : atList p q + word (24 + q.event.header.count.toNat) = dest p q := by
        rw [Nat.add_comm, word, BitVec.ofNat_add, BitVec.ofNat_toNat, ← BitVec.add_assoc]; rfl
      simp only [QRoom.headerBytes,QReset.size,QReset.kind,enqueue,loc,plus]
      rfl
    · rw [if_pos (room.mpr fits),if_neg fits]

end Libp2p.QuicStreamReset
