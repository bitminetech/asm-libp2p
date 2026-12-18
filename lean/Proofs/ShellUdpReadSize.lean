import Proofs.ShellUdpReadPlan

namespace Libp2p.ShellUdpRead

theorem alignedMask (x : Word) :
    x &&& 0xfffffffffffffff8#64 = (x >>> 3) <<< 3 := by
  rw [show 0xfffffffffffffff8#64 = BitVec.allOnes 64 <<< 3 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ushiftRight]
  by_cases h : j < 3
  · simp [h]
  · simp [hj,h,show 3 + (j - 3) = j by omega,show j - 3 < 64 by omega]

theorem sizeWord (n : Nat) (h : n ≤ 2048) :
    (word n + 71#64) &&& 0xfffffffffffffff8#64 = word (size n) := by
  rw [alignedMask,← BitVec.toNat_inj]
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_add,word,BitVec.toNat_ofNat,size]
  omega

end Libp2p.ShellUdpRead
