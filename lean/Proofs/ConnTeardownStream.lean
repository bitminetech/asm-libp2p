import Proofs.ConnTeardownGeometry
import Proofs.StreamKillReference

namespace Libp2p.ConnTeardown

variable {q : Request} {r : StreamKill.Request}

theorem Member.slot (h : Member q r) :
    word r.free.streams + StreamFree.index r.free * 368 = StreamKill.slot r := by
  obtain ⟨i,_,eq⟩ := h.valid.free.slotValid
  unfold StreamFree.index StreamKill.slot
  rw [eq, StreamIndex.slotIndex_slotOffset, StreamAt.slotOffset, word, StreamKill.word, BitVec.ofNat_add,
      BitVec.ofNat_mul]
  rfl

theorem Member.present (h : Member q r) : StreamFree.index r.free ≠ -1 := by
  obtain ⟨i,hi,eq⟩ := h.valid.free.slotValid
  unfold StreamFree.index
  rw [eq, StreamIndex.slotIndex_slotOffset]
  have bound := h.valid.free.count
  intro bad
  have seen := congrArg BitVec.toNat bad
  rw [StreamFree.word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at seen
  change i = 18446744073709551615 at seen
  omega

theorem Member.ownerOffset (h : Member q r) : StreamFree.conn r.free = conn q := by
  rw [StreamFree.conn,h.connections,h.owner]; rfl

theorem Member.predecessor (h : Member q r) :
    word (conn q) + 1520 = word (StreamFree.left r.free) := by
  rw [StreamFree.left, if_pos h.first, h.ownerOffset, word, BitVec.ofNat_add]
  rfl

theorem successor (r : StreamKill.Request) (next : r.free.next ≠ -1) :
    word r.free.streams + r.free.next * 368 + 120 = word (StreamFree.right r.free) := by
  rw [StreamFree.right,if_neg next,word,BitVec.ofNat_add,BitVec.ofNat_add,
    BitVec.ofNat_mul,BitVec.ofNat_toNat]
  rfl

theorem gossipKind (k : Word) : k - 1 < 2 ↔ k = 1 ∨ k = 2 := by
  have h : k - 1 < 2 ↔ k - 1 = 0 ∨ k - 1 = 1 := by
    rw [BitVec.lt_def,← BitVec.toNat_inj,← BitVec.toNat_inj]
    change (k-1).toNat < 2 ↔ (k-1).toNat = 0 ∨ (k-1).toNat = 1
    omega
  rw [h, BitVec.sub_eq_iff_eq_add, BitVec.sub_eq_iff_eq_add]
  rfl

theorem Member.peerOffset (h : Member q r) (kind : r.kind - 1 < 2) (peer : r.free.peer ≠ -1) :
    word q.peers + r.free.peer * 184 = word (StreamFree.gossip r.free) := by
  rw [StreamFree.gossip,if_pos ⟨(gossipKind _).mp kind,peer⟩,h.peers,
    word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat]
  rfl

theorem Member.rowPresent (h : Member q r) (kind : r.kind - 1 < 2) (peer : r.free.peer ≠ -1) :
    word (StreamFree.gossip r.free) ≠ 0 := by
  have v := h.valid.free
  have owner := v.owner
  have rows := v.rows
  have size := v.gossipFit
  have cap := v.reset.heap
  have pos : 0 < StreamFree.gossip r.free := by
    rw [StreamFree.gossip,if_pos ⟨(gossipKind _).mp kind,peer⟩]
    omega
  have endBound : r.free.extent < 2^64 := cap.extent
  intro bad
  have eq := congrArg BitVec.toNat bad
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
  exact Nat.ne_of_gt pos eq

theorem headerShift (w : Word) : (w + 4294967296) <<< 32 = w <<< 32 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
  change w * _ + 0#64 = _
  rw [BitVec.add_zero]

theorem Member.generation (h : Member q r) :
    ((r.free.generation + 4294967296) <<< 32) >>> 32 = r.free.generation := by
  rw [headerShift]
  apply BitVec.eq_of_toNat_eq
  have bound := h.valid.free.generation
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show r.free.generation.toNat * 2^32 < 2^64 by omega)]
  exact Nat.mul_div_cancel _ (by decide)

theorem streamHandle (r : StreamKill.Request) :
    StreamFree.index r.free ||| ((r.free.generation + 4294967296) <<< 32) = r.handle := by
  rw [headerShift,BitVec.or_comm]
  rfl

theorem dialCursor (q : Request) (a : Word) :
    a + word q.offset + word (q.used+32) - 32 = a + word (reservation q).cursor := by
  simp only [reservation,ShellEvent.Request.cursor,word,BitVec.ofNat_add,← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ 32

end Libp2p.ConnTeardown
