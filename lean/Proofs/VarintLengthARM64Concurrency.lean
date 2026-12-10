import Proofs.VarintLengthARM64
namespace Libp2p.VarintLength.ARM64
open Arm64
/-- Independent byte stores commute (adapted from asm-discv5). -/
theorem write8_commute (m : Memory) (a b : BitVec 64) (left right : BitVec 8) (disjoint : a ≠ b) :
    (m.write8 a left).write8 b right = (m.write8 b right).write8 a left := by
  ext p
  by_cases x : p = a
  · subst p
    simp [Memory.write8, Memory.rawPerm, disjoint]
  · by_cases y : p = b
    · subst p
      simp [Memory.write8, Memory.rawPerm, disjoint.symm]
    · simp [Memory.write8, x, y]

theorem write64_commute_patch (m : Memory) (p a : BitVec 64) (v : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 8, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.write8 a b).write64 p v = (m.write64 p v).write8 a b := by
  have h0 := apart 0
  change a ≠ p + 0#64 at h0
  have h1 := apart 1
  change a ≠ p + 1#64 at h1
  have h2 := apart 2
  change a ≠ p + 2#64 at h2
  have h3 := apart 3
  change a ≠ p + 3#64 at h3
  have h4 := apart 4
  change a ≠ p + 4#64 at h4
  have h5 := apart 5
  change a ≠ p + 5#64 at h5
  have h6 := apart 6
  change a ≠ p + 6#64 at h6
  have h7 := apart 7
  change a ≠ p + 7#64 at h7
  simp only [Memory.write64, write8_commute _ a (p + 0#64) b _ h0,
    write8_commute _ a (p + 1#64) b _ h1,
    write8_commute _ a (p + 2#64) b _ h2,
    write8_commute _ a (p + 3#64) b _ h3,
    write8_commute _ a (p + 4#64) b _ h4,
    write8_commute _ a (p + 5#64) b _ h5,
    write8_commute _ a (p + 6#64) b _ h6,
    write8_commute _ a (p + 7#64) b _ h7]

theorem read64_patch (m : Memory) (p a : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    (m.write8 a b).read64 p = m.read64 p := by
  have cell (i : Fin 8) : (m.write8 a b).cells (p + BitVec.ofNat 64 i.val) =
      m.cells (p + BitVec.ofNat 64 i.val) := by simp [Memory.write8, apart i]
  have h0 := cell 0
  change (m.write8 a b).cells (p + 0#64) = m.cells (p + 0#64) at h0
  have h1 := cell 1
  change (m.write8 a b).cells (p + 1#64) = m.cells (p + 1#64) at h1
  have h2 := cell 2
  change (m.write8 a b).cells (p + 2#64) = m.cells (p + 2#64) at h2
  have h3 := cell 3
  change (m.write8 a b).cells (p + 3#64) = m.cells (p + 3#64) at h3
  have h4 := cell 4
  change (m.write8 a b).cells (p + 4#64) = m.cells (p + 4#64) at h4
  have h5 := cell 5
  change (m.write8 a b).cells (p + 5#64) = m.cells (p + 5#64) at h5
  have h6 := cell 6
  change (m.write8 a b).cells (p + 6#64) = m.cells (p + 6#64) at h6
  have h7 := cell 7
  change (m.write8 a b).cells (p + 7#64) = m.cells (p + 7#64) at h7
  simp only [Memory.read64, Memory.read8]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
end Libp2p.VarintLength.ARM64
