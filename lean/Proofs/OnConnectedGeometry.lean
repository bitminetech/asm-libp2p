import Proofs.OnConnectedReference

namespace Libp2p.OnConnected

def slotOffset (q : Request) := (index q).toNat * 1680 + q.geom.start

theorem fitsState {q : Request} (v : Valid q) (h : inTable q) :
    slotOffset q + 1680 ≤ extent q := by
  have c := v.geometry.countLimit
  rw [inTable,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  unfold extent slotOffset
  omega

theorem loc (q : Request) : offset q = word (slotOffset q) := by
  simp [offset,slotOffset,word,BitVec.ofNat_add,BitVec.ofNat_mul]

end Libp2p.OnConnected
