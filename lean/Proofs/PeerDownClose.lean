import Proofs.PeerDownBytes

namespace Libp2p.PeerDown
set_option maxRecDepth 5000

theorem lowMask (x : Word) :
    ((x <<< 32) >>> 32) = x &&& 4294967295 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    BitVec.toNat_and]
  change _ = x.toNat &&& (2^32-1)
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem nextHeader (q : Request) (on : retained q) :
    (((1#32 ++ q.generation) + 1#64) &&& 4294967295) + 8589934592 = nextSlot q := by
  have append (x y : BitVec 32) : (x ++ y).toNat = x.toNat * 2^32 + y.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [nextSlot,if_pos on]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_and,BitVec.toNat_add,append,append,BitVec.toNat_add]
  rw [show (4294967295 : Word).toNat = 2^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat,show (8589934592 : Word).toNat = 8589934592 by decide,
    show (1 : BitVec 32).toNat = 1 by decide]
  omega

theorem nextShift (q : Request) (on : retained q) :
    ((((1#32 ++ q.generation) + 1#64) <<< 32) >>> 32) + 8589934592 = nextSlot q := by
  rw [lowMask,nextHeader q on]

theorem rowCount (a : Args) :
    word a.q.departure.rows.length <<< 3 = word a.q.release.count := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word,BitVec.toNat_ofNat]
  change _ = (a.q.departure.rows.length * 8) % 2^64
  omega

end Libp2p.PeerDown
