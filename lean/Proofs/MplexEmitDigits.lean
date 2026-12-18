import Proofs.MplexEmitBounds
import Requirements.MplexEmitReceipts

namespace Libp2p.MplexEmit

theorem wireParts (q : Request) (h : Header) :
    Header.bytes q h = bytes (key q h) ++ bytes h.length :=
  List.map_append

theorem wireSize (q : Request) (h : Header) :
    Header.size q h = word (bytes (key q h)).length + word (bytes h.length).length := by
  rw [Header.size,wireParts,List.length_append,word,BitVec.ofNat_add]

theorem wireRange (v : Word) : 1 ≤ (bytes v).length ∧ (bytes v).length ≤ 10 := by
  simp only [bytes,List.length_map]
  exact ⟨List.length_pos_iff.mpr (VarintPut.reference_nonempty _),VarintPut.reference_length_le _⟩

theorem tenRange (v : Word) : v.toNat < 10^20 :=
  Nat.lt_trans v.isLt (by decide)

theorem decimalStep {v : Word} {k : Nat} (limit : v.toNat < 10^(k+1)) :
    (v/10).toNat < 10^k := by
  rw [Nat.pow_succ] at limit
  change v.toNat / 10 < 10^k
  exact (Nat.div_lt_iff_lt_mul (by decide)).2 limit

theorem decimalMore {v : Word} {k : Nat} (limit : v.toNat < 10^(k+1)) (more : v/10 ≠ 0) :
    0 < k := by
  have small := decimalStep limit
  apply Nat.pos_of_ne_zero
  intro eq
  subst k
  apply more
  apply BitVec.eq_of_toNat_eq
  simpa using small

theorem decimalDigit (v : Word) : v - v / 10 * 10 = v % 10 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub,BitVec.toNat_mul,BitVec.toNat_udiv,BitVec.toNat_umod]
  change (2^64 - v.toNat / 10 * 10 % 2^64 + v.toNat) % 2^64 = v.toNat % 10
  omega

theorem digitCount (v : Word) (k : Nat) : 0 < (digits v (k+1)).length := by
  rw [digits,List.length_cons]
  exact Nat.succ_pos _

theorem nameRange (q : Request) : 1 ≤ (name q).length ∧ (name q).length ≤ 20 :=
  ⟨by simpa only [name,List.length_reverse] using digitCount q.id 19,nameBound q⟩

theorem sideCases (f : Word) : f &&& 1#64 = 0#64 ∨ f &&& 1#64 = 1#64 := by
  have le : (f &&& 1#64).toNat ≤ 1 := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  bv_omega

end Libp2p.MplexEmit
