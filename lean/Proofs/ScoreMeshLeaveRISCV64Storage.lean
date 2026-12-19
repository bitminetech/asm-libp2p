import Proofs.ScoreMeshLeaveRISCV64Loop

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

theorem savedFrame (e : Boundary c p s) : Frame c p s (saved c p s) :=
  Frame.word e (Delta.refl _ _ _) (.inr (.inr (.inr (.inr rfl)))) _

theorem savedLink (e : Boundary c p s) : loadWord p (saved c p s) (c.frame+40) = c.caller :=
  latest e _ (.inl (.inr (.inr (.inr (.inr rfl))))) _

theorem argFrame (e : Boundary c p s) (d : Word) : Frame c p s (args c p s d) := by
  have savedCellFrame := Frame.word e (savedFrame e) (a:=c.frame+24) (.inr (.inr (.inr (.inl rfl)))) c.cell
  have first := Frame.word e savedCellFrame (.inl rfl) d
  have second := Frame.word e first (.inr (.inl rfl)) d
  exact Frame.word e second (.inr (.inr (.inl rfl))) _

theorem squareFrame (e : Boundary c p s) (d : Word) : Frame c p s (squared c p s d) :=
  Frame.word e (argFrame e d) (.inl rfl) _

theorem argValues (e : Boundary c p s) (d : Word) :
    loadWord p (args c p s d) (c.frame) = d ∧
    loadWord p (args c p s d) (c.frame+8) = d ∧
    loadWord p (args c p s d) (c.frame+16) = 0 := by
  unfold args savedCell saved
  refine ⟨?_,?_,?_⟩
  · rw [away e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inl rfl))) (by bv_omega) _,
      away e (.inl (.inr (.inl rfl))) (canRead (.inl (.inl rfl))) (by bv_omega) _,
      latest e _ (.inl (.inl rfl)) _]
  · rw [away e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inl rfl)))) (by bv_omega) _,
      latest e _ (.inl (.inr (.inl rfl))) _]
  · rw [latest e _ (.inl (.inr (.inr (.inl rfl)))) _]

theorem squareValues (e : Boundary c p s) (d : Word) :
    loadWord p (squared c p s d) (c.frame) = product d ∧
    loadWord p (squared c p s d) (c.frame+24) = c.cell ∧
    loadWord p (squared c p s d) (c.frame+40) = c.caller := by
  unfold squared args savedCell saved
  refine ⟨?_,?_,?_⟩
  · rw [latest e _ (.inl (.inl rfl)) _]
  · rw [away e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))) (by bv_omega) _,
      away e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))) (by bv_omega) _,
      away e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))) (by bv_omega) _,
      away e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))) (by bv_omega) _,
      latest e _ (.inl (.inr (.inr (.inr (.inl rfl))))) _]
  · rw [away e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (rfl))))))) (by bv_omega) _,
      away e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inr (rfl))))))) (by bv_omega) _,
      away e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inr (.inr (.inr (rfl))))))) (by bv_omega) _,
      away e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (rfl))))))) (by bv_omega) _,
      away e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inr (rfl))))))) (by bv_omega) _,
      latest e _ (.inl (.inr (.inr (.inr (.inr (rfl)))))) _]

end Libp2p.ScoreMeshLeave.RISCV64
