import Proofs.VarintLengthRISCV64Output

set_option linter.unusedSimpArgs false

namespace Libp2p.VarintLength.RISCV64
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Physical writes to separate bytes commute. -/
theorem patchByte_commute (s : Machine) (a b : Address) (x y : BitVec 8)
    (apart : a ≠ b) : patchByte (patchByte s a x) b y = patchByte (patchByte s b y) a x := by
  have apartNat : a.toNat ≠ b.toNat := fun h => apart (BitVec.eq_of_toNat_eq h)
  have memEq : (s.mem.insert a.toNat x).insert b.toNat y =
      (s.mem.insert b.toNat y).insert a.toNat x := by
    apply Std.ExtHashMap.ext_getElem?
    intro key
    by_cases ka : key = a.toNat
    · subst key
      simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, apartNat, apartNat.symm, if_false, if_true]
    · by_cases kb : key = b.toNat
      · subst key
        simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, apartNat, apartNat.symm, if_false, if_true]
      · simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, ka, kb, Ne.symm ka, Ne.symm kb, if_false, if_true]
  simp only [patchByte]
  rw [memEq]

/-- An output word commutes with every peer byte write outside that word. -/
theorem patchWord_commute_peer (s : Machine) (physical peer value : Address) (byte : BitVec 8)
    (apart : ∀ i < 8, peer ≠ physical + BitVec.ofNat 64 i) :
    patchWord (patchByte s peer byte) physical value = patchByte (patchWord s physical value) peer byte := by
  have fold (indices : List Nat) (bound : ∀ i ∈ indices, i < 8) (state : Machine) :
      indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) (patchByte state peer byte) =
      patchByte (indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) state) peer byte := by
    induction indices generalizing state with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [patchByte_commute state peer (physical + BitVec.ofNat 64 i) byte _
        (apart i (bound i (by simp)))]
      exact ih (by intro j hj; exact bound j (by simp [hj])) _
  exact fold (List.range 8) (by intro i hi; simpa using hi) s

end Libp2p.VarintLength.RISCV64
