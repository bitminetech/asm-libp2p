import Requirements.DerDecodeBaseline
import Proofs.DerGetBaseline

namespace Libp2p.DerDecode

open Discv5.Baseline (Address)
open Libp2p.DerGet (address add_toNat region)
open Libp2p.DerContract (Profile Load)

theorem actualIntegerDistance {p : Profile} {outer : Load p} (_linked : Incoming outer) :
    integerActual outer = outer.actualEntry - BitVec.ofNat 64 (integerDistance p) := by
  rw [integerActual, integerEntry, outer.entryIdentity]
  bv_omega

theorem nestedLoad {p : Profile} {outer : Load p} (linked : Incoming outer) {site bound : Nat}
    (siteRegistered : site ∈ integerSites p) (within : site < bound) (valid : (region outer.actualEntry bound).Valid) :
    ∃ inner : Load p, Nested outer inner site := by
  have offSmall : site < 2 ^ 64 := by
    change outer.actualEntry.toNat + bound ≤ 2 ^ 64 at valid
    omega
  have integerNat : (integerActual outer).toNat = outer.actualEntry.toNat - integerDistance p := by
    have low := linked.2.1
    rw [actualIntegerDistance linked]
    have hd : (BitVec.ofNat 64 (integerDistance p)).toNat = integerDistance p := by
      cases p <;> decide
    have ordered : BitVec.ofNat 64 (integerDistance p) ≤ outer.actualEntry := by
      change (BitVec.ofNat 64 (integerDistance p)).toNat ≤ outer.actualEntry.toNat
      rw [hd]
      exact low
    rw [BitVec.toNat_sub_of_le ordered, hd]
  have actualSum : (address outer.actualEntry site).toNat = outer.actualEntry.toNat + site :=
    add_toNat outer.actualEntry valid within
  have linkedSum : (address (outer.linkedEntry) site).toNat = (outer.linkedEntry).toNat + site := by
    have limit : (outer.linkedEntry).toNat + site < 2 ^ 64 := by
      exact linked.2.2 site siteRegistered
    simp [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offSmall,
      Nat.mod_eq_of_lt limit]
  let inner : Load p := {
    linkedEntry := integerEntry outer
    linkedCall := address (outer.linkedEntry) site
    slide := outer.slide
    actualEntry := integerActual outer
    actualCall := address outer.actualEntry site
    entryIdentity := rfl
    callIdentity := by rw [outer.entryIdentity]; unfold address; bv_omega
    pageSlide := outer.pageSlide
    elfFixed := outer.elfFixed
    entryNoWrap := by
      have linear := outer.entryNoWrap
      have shift : (integerEntry outer).toNat = outer.linkedEntry.toNat - integerDistance p := by
        have hd : (BitVec.ofNat 64 (integerDistance p)).toNat = integerDistance p := by
          cases p <;> decide
        have ordered : BitVec.ofNat 64 (integerDistance p) ≤ outer.linkedEntry := by
          change (BitVec.ofNat 64 (integerDistance p)).toNat ≤ outer.linkedEntry.toNat
          rw [hd]
          exact linked.1
        rw [integerEntry, BitVec.toNat_sub_of_le ordered, hd]
      have linkedLow := linked.1
      have low := linked.2.1
      rw [integerNat]
      omega
    callNoWrap := by
      have linear := outer.entryNoWrap
      rw [actualSum, linkedSum]
      omega
    displacement := integerEntry outer - address (outer.linkedEntry) site
    linkedTarget := by bv_omega
  }
  exact ⟨inner, rfl, rfl, rfl, rfl, rfl⟩

end Libp2p.DerDecode
