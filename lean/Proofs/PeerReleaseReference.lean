import Reference.PeerRelease

namespace Libp2p.PeerRelease

theorem bounds {q : Request} (v : Valid q) :
    q.span = q.topics * 64 ∧ q.count ≤ 32768 := by
  unfold Request.span Request.count
  unfold Valid at v
  omega

theorem cell_zero (row : Word) : cell row 0 = row := by simp [cell, displacement]

theorem cell_next (row : Word) (i : Nat) : cell row i + 8 = cell row (i+1) := by
  simp [cell, displacement, Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc]

theorem displacement_next (i : Nat) : displacement i + 1 = displacement (i+1) := by
  simp [displacement, BitVec.ofNat_add]

theorem displacement_ne {q : Request} (v : Valid q) {i : Nat} (hi : i < q.count) :
    displacement i ≠ BitVec.ofNat 64 q.count := by
  intro eq
  have s := (bounds v).2
  have h := congrArg BitVec.toNat eq
  simp only [displacement, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : q.count < 2^64)] at h
  omega

end Libp2p.PeerRelease
