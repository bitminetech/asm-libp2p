import Proofs.ChunkTakeFields
import Proofs.QuicEmitCompose
import Proofs.QuicEmitMove
import Requirements.QuicEmitBoundary

namespace Libp2p.QuicEmit

variable {q : Request} {s : Cursor} {h : Chunk} {xs : List Chunk}

theorem streamBounds (q : Request) : q.slot % 8 = 0 ∧ 2008 ≤ q.slot ∧ q.slot + 368 ≤ q.extent := by
  have lo := q.pick.valid.fixed
  have al := q.pick.valid.aligned
  have hi := q.pick.valid.fits
  have inside := q.pick.inside
  unfold Request.slot Slot.recordOffset
  rw [q.pick.stream] at hi ⊢
  change _ + _ * 368 ≤ _ at hi
  change (_ + _ * 368) % 8 = 0 ∧ 2008 ≤ _ + _ * 368 ∧ _ + _ * 368 + 368 ≤ _
  omega

theorem stateField (q : Request) (i : Nat) (al : i%8 = 0) (hi : i+8 ≤ 2008) : Fits q i :=
  ⟨al,by have := streamBounds q; omega⟩

theorem streamField (q : Request) (i : Nat) (al : i%8 = 0) (hi : i+8 ≤ 368) :
    Fits q (q.slot+i) := by
  have := streamBounds q
  unfold Fits
  omega

theorem headFacts (v : Ready q s) (eq : s.queue = h::xs) :
    s.head = h.heap.offset ∧ h.heap.offset ≠ -1 ∧
    Fits q (h.heap.offset.toNat+8) ∧ Fits q (h.heap.offset.toNat+16) := by
  obtain ⟨ne,cap,val⟩ := v.queue h xs eq
  have data : h.heap.offset.toNat+24 ≤ h.heap.extent ∧ h.heap.offset.toNat % 8 = 0 :=
    (ChunkTake.offsetFacts val).2
  have := v.capacity
  exact ⟨by simp [Cursor.head,eq],ne,by unfold Fits; omega,by unfold Fits; omega⟩

theorem recordFacts (v : Ready q s) (n : Nat) (size : n ≤ s.room.toNat) :
    (q.events+s.pos)%8 = 0 ∧ 24 ≤ q.events+s.pos ∧ q.events+s.pos+n ≤ q.extent := by
  rw [room_nat v.valid] at size
  have := v.capacity
  have := v.aligned
  have bound : 24 + s.header.count.toNat ≤ s.header.size.toNat := v.valid.2.1
  have := v.valid.2.2
  unfold Cursor.pos
  omega

theorem recordField (v : Ready q s) (i : Nat) (al : i%8 = 0) (size : i+8 ≤ s.room.toNat) :
    Fits q (q.events+(s.pos+i)) := by
  have := recordFacts v _ size
  unfold Fits
  omega

theorem reserveSize {r : QEvent.Reservation} (v : Ready q s) (hdr : r.header = s.header)
    (ok : r.enough) : r.request.size.toNat ≤ s.room.toNat := by
  rw [room_nat v.valid]
  unfold QEvent.Reservation.enough at ok
  rw [hdr] at ok
  exact ok

theorem recordNonzero {p : Word} (v : Ready q s) (space : 24 ≤ s.room.toNat)
    (bound : p.toNat + q.extent ≤ 2^64) :
    p + (word q.events + word s.pos) ≠ 0 := by
  obtain ⟨_,lo,hi⟩ := recordFacts v _ space
  intro bad
  have eq := congrArg BitVec.toNat bad
  rw [← BitVec.ofNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,show (0 : Word).toNat = 0 by decide] at eq
  omega

theorem payloadMask {p : Word} (v : Ready q s) (al : p.toNat % 8 = 0) :
    let pos := p + (word q.events + (word s.pos + 32))
    pos &&& 7 = 0 ∧ pos &&& 0xfffffffffffffff8#64 = pos := by
  intro pos
  have align : pos.toNat % 8 = 0 := by
    have := v.aligned
    have := v.valid.2.2
    simp only [pos,Cursor.pos,word,BitVec.toNat_add,BitVec.toNat_ofNat,show (32 : Word).toNat = 32 by decide]
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change pos.toNat &&& (2^3 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact align
  · rw [alignedMask]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    have := pos.isLt
    omega

end Libp2p.QuicEmit
