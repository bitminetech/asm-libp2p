import Proofs.YamuxEmitARM64Effects
import Models.YamuxEmitARM64Segments

namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem allowed.grantAt128 (s : State) (i : Fin 208) (within : i.val = 128 ∨ i.val = 129 ∨ i.val = 130 ∨ i.val = 131 ∨ i.val = 132 ∨ i.val = 133 ∨ i.val = 134 ∨ i.val = 135 ∨ i.val = 136 ∨ i.val = 137 ∨ i.val = 138 ∨ i.val = 139 ∨ i.val = 140 ∨ i.val = 141 ∨ i.val = 142 ∨ i.val = 143) (aligned : s.spAligned = true) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  change i < 208 at hi
  change i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 at within
  rcases within with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,PeerRelease.ARM64.permitted,instructions,aligned,address,r64,evalAddrMode,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals first | exact h | exact h.2 | trivial


end Libp2p.YamuxEmit.ARM64
