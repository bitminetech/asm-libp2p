import Reference.ShellClock
import X86.Semantics

namespace Libp2p.ShellClock.X86_64
open X86
set_option linter.unusedSimpArgs false

theorem qtrunc (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
theorem masked (v : Val) : v &&& 4294967295#64 = (v.setWidth 32).setWidth 64 := by
  change v &&& (BitVec.allOnes 32).setWidth 64 = _
  ext j hj
  simp only [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_setWidth]
  simp [hj,Bool.and_comm]

theorem zero32 (v : Val) : (v.setWidth 32).setWidth 64 = 0#64 ↔ LowZero v := by
  exact ⟨fun h => by simpa [LowZero] using congrArg (BitVec.setWidth 32) h, fun h => by
    unfold LowZero at h
    rw [h]; rfl⟩

theorem narrow (v d : Word) (hd : 0 < d.toNat) :
    Value.divPairU .q 0 v d = some (v/d, word (v.toNat % d.toNat)) := by
  have h := Nat.lt_of_le_of_lt (Nat.div_le_self v.toNat d.toNat) v.isLt
  have eq : word (v.toNat / d.toNat) = v/d := by
    apply BitVec.eq_of_toNat_eq
    simpa [word] using Nat.mod_eq_of_lt h
  simp [Value.divPairU,Value.dividendU,Value.uval,qtrunc,Size.bits,
    Nat.ne_of_gt hd, Nat.not_le.mpr h,← eq,word]

theorem low (v d : Word) : (Value.mulPair .q v d).1 = v*d := by
  apply BitVec.eq_of_toNat_eq
  simp [Value.mulPair,Value.uval,qtrunc,Size.bits]

theorem wide {c f : Word} (h : CounterRange c f) :
    Value.divPairU .q (Value.mulPair .q c 1000000).2 (c*1000000) f =
      some (windowsUs c f,word (c.toNat*1000000 % f.toNat)) := by
  have hr : c.toNat * 1000000 / 2^64 < 2^64 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    have := c.isLt
    omega
  have n : Value.dividendU .q (Value.mulPair .q c 1000000).2 (c*1000000) = c.toNat*1000000 := by
    simp only [Value.dividendU,Value.mulPair,Value.uval,qtrunc,Size.bits,BitVec.toNat_ofNat,BitVec.toNat_mul]
    change c.toNat * 1000000 / 2^64 % 2^64 * 2^64 + c.toNat*1000000 % 2^64 = _
    rw [Nat.mod_eq_of_lt hr,Nat.mul_comm, Nat.div_add_mod]
  unfold Value.divPairU
  rw [n]
  simp [Value.uval,qtrunc,Nat.ne_of_gt h.positive,Size.bits,
    Nat.not_le.mpr h.scaled,windowsUs,word]
end Libp2p.ShellClock.X86_64
