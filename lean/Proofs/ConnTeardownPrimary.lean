import Proofs.ConnTeardownGeometry
import Proofs.ConnTeardownIndex
import Proofs.ConnTeardownParcel

namespace Libp2p.ConnTeardown

def preparedQuery (a : Args) :=
  updateWord (updateWord (updateWord emptyWords 64 a.q.peer) 72 (word (conn a.q))) 56 a.peer

def heldQuery (a : Args) :=
  updateWord (preparedQuery a) 80 (word (alternate a.q))

theorem rowOffset (q : Request) : q.peer * 184#64 + word q.peers = word (peerOffset q) := by
  rw [peerOffset,word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.add_comm]
  rfl

theorem primaryTest {a : Args} (g : Geometry a) (bound : a.q.peer ≠ -1) :
    a.q.primary * 1680#64 + word a.q.connections = word (conn a.q) ↔
      a.q.primary = word a.q.index := by
  have f := (g.peerLayout bound).2.2.2
  have f1 := (PeerOther.record_bounds g.layout f).2.2.2
  have f2 := (PeerOther.record_bounds g.layout g.within).2.2.2
  unfold PeerOther.stride at f1 f2
  have h : a.q.primary * 1680#64 + word a.q.connections =
      word (a.q.connections + a.q.primary.toNat*1680) := by
    rw [BitVec.add_comm,word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat]
    rfl
  rw [h,conn,← BitVec.toNat_inj,← BitVec.toNat_inj]
  simp only [word,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a.q.connections + a.q.primary.toNat*1680 < 2^64 by omega),
    Nat.mod_eq_of_lt (show a.q.connections + a.q.index*1680 < 2^64 by omega),
    Nat.mod_eq_of_lt (show a.q.index < 2^64 by omega)]
  omega

theorem altTest {a : Args} (g : Geometry a) :
    word (alternate a.q) = 0 ↔ alternate a.q = 0 := by
  by_cases zero : alternate a.q = 0
  · simp [zero,word]
  obtain ⟨hi,eq⟩ := otherRecord a.q zero
  have f := (PeerOther.record_bounds g.layout hi).2.2.2
  unfold PeerOther.stride at f
  rw [← BitVec.toNat_inj,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

end Libp2p.ConnTeardown
