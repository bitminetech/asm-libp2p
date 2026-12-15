import Proofs.MplexHeaderRISCV64Boundary
import Proofs.ShellPollSetRISCV64Boundary
import Proofs.ConnOutReference
import Requirements.MsPutRISCV64Equal

namespace Libp2p.ConnOut.RISCV64
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord patchByte)
open MplexHeader.RISCV64 (mapped_saved_word mapped_equal)

theorem laws (p : Placement) (a : Address)
    (distinct : ∀ i < 144, ∀ j < 144,
      p.physical (address a i) = p.physical (address a j) → i = j)
    (contig : ∀ i < 8, p.physical (address a i) = p.physical a + BitVec.ofNat 64 i) :
    StageLaws (MsPut.RISCV64.writeByte p) (MsPut.RISCV64.store p)
      (fun s => (p.view s).byteAt) (fun s w => mappedBytes (p.view s) w 8) a := by
  constructor
  · intro s i j v hi hj
    change ((patchByte s (p.physical (address a i)) v).mem[(p.physical (address a j)).toNat]?).getD 0 = _
    simp only [patchByte, Std.ExtHashMap.getElem?_insert,beq_iff_eq,BitVec.toNat_inj]
    by_cases e : j = i
    · subst j; rw [if_pos rfl,if_pos rfl]; rfl
    rw [if_neg (fun h => e (distinct j hj i hi h.symm)),if_neg e]
    rfl
  · exact fun s v => mapped_saved_word p s a v contig
  · intro s j v lo hi
    change ((patchWord s (p.physical a) v).mem[(p.physical (address a j)).toNat]?).getD 0 = _
    rw [ShellPollSet.RISCV64.patchWord_outside]
    · rfl
    intro k hk eq
    have := distinct j hi k (by omega) (eq.trans (contig k hk).symm)
    omega
  · intro s i v lo hi
    apply mapped_equal 8
    intro j hj
    change ((patchByte s (p.physical (address a i)) v).mem[(p.physical (address a j)).toNat]?).getD 0 = _
    simp only [patchByte, Std.ExtHashMap.getElem?_insert,beq_iff_eq,BitVec.toNat_inj]
    rw [if_neg (fun e => absurd (distinct i hi j (by omega) e) (by omega))]
    rfl

end Libp2p.ConnOut.RISCV64
