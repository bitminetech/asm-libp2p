import Reference.ConnTeardown
import Proofs.HandleReference
import Proofs.PeerOther

namespace Libp2p.ConnTeardown

private theorem found (p : Word) (excluded cursor : Nat) (es : List PeerOther.Entry)
    (hit : (PeerOther.search p excluded cursor es).1 ≠ 0) :
    ∃ i < es.length, (PeerOther.search p excluded cursor es).1 = cursor + i * 1680 := by
  induction es generalizing cursor with
  | nil => simp [PeerOther.search] at hit
  | cons h t ih =>
    have next (nz : (PeerOther.search p excluded (cursor + PeerOther.stride) t).1 ≠ 0) :
        ∃ i < (h :: t).length, (PeerOther.search p excluded (cursor + PeerOther.stride) t).1 =
          cursor + i * 1680 := by
      obtain ⟨i, hi, eq⟩ := ih _ nz
      exact ⟨i+1, by simpa using hi, by rw [eq]; unfold PeerOther.stride; omega⟩
    simp only [PeerOther.search] at hit ⊢
    by_cases same : cursor = excluded
    · rw [if_pos same] at hit ⊢
      exact next hit
    rw [if_neg same] at hit ⊢
    by_cases closed : h.phase ≠ 6#32
    · rw [if_pos closed] at hit ⊢
      exact next hit
    rw [if_neg closed] at hit ⊢
    by_cases diff : h.peer ≠ p
    · rw [if_pos diff] at hit ⊢
      exact next hit
    rw [if_neg diff]
    exact ⟨0, by simp, by simp⟩

theorem otherRecord (q : Request) (hit : alternate q ≠ 0) :
    newIndex q < q.entries.length ∧ alternate q = q.connections + newIndex q * 1680 := by
  have eq : alternate q = (PeerOther.search q.peer (conn q) q.connections q.entries).1 :=
    (PeerOther.search_reference _ _ _ _).symm
  obtain ⟨i, hi, h⟩ := found _ _ _ _ (eq ▸ hit : (PeerOther.search q.peer (conn q) q.connections q.entries).1 ≠ 0)
  have off := eq.trans h
  have ndx : newIndex q = i := by
    simp only [newIndex, off, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by decide : 0 < 1680)]
  exact ndx.symm ▸ And.intro hi off

private theorem bits (w : Word) :
    ((w <<< 27) >>> 32) = (w.extractLsb' 5 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  have : 32 + j - 27 = 5 + j := by omega
  by_cases low : j < 32
  · simp [low, hj, this, show 32+j < 64 by omega, show 27 ≤ 32+j by omega]
  · simp [low, hj, show ¬32+j < 64 by omega]

theorem takeoverIndex (q : Request) (hit : alternate q ≠ 0)
    (g : PeerOther.Geometry state extent q.connections q.entries.length) :
    ((((word (alternate q) - word q.connections) * 0x1b1fb1fb2) <<< 27) >>> 32) =
      word (newIndex q) := by
  obtain ⟨hi, eq⟩ := otherRecord q hit
  have bound := g.countFits
  unfold PeerOther.maxConnectionSlots at bound
  have small : newIndex q < 2^32 := by omega
  let pick : Handle.Selection extent := {
    table := ⟨.connection, q.connections, q.entries.length⟩
    index := newIndex q
    valid := ⟨g.headerFits,g.alignedTable,g.tableFits,by have := g.endFits; omega⟩
    inside := hi
    indexFits := small }
  rw [bits, eq]
  have scale := Handle.scaled_index pick
  change (((word (q.connections + newIndex q * 1680) - word q.connections) * 0x1b1fb1fb2).extractLsb' 5 32) =
    BitVec.ofNat 32 (newIndex q) at scale
  rw [scale]
  apply BitVec.eq_of_toNat_eq
  simp [word, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (show newIndex q < 2^64 by omega)]

theorem directionBits (q : Request) :
    direction q &&& 1 = q.replacement.flags &&& 1 ∧
    direction q &&& (~~~1) = q.peerFlags &&& (~~~1) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j h <;>
    by_cases zero : j = 0 <;> simp [direction, zero, h]

end Libp2p.ConnTeardown
