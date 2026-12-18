import Proofs.YamuxEmitARM64Effects
import Models.YamuxEmitARM64Segments

namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem allowed.grantAt144 (s : State) (i : Fin 208) (within : i.val = 144 ∨ i.val = 145 ∨ i.val = 146 ∨ i.val = 147 ∨ i.val = 148 ∨ i.val = 149 ∨ i.val = 150 ∨ i.val = 151 ∨ i.val = 152 ∨ i.val = 153 ∨ i.val = 154 ∨ i.val = 155 ∨ i.val = 156 ∨ i.val = 157 ∨ i.val = 158 ∨ i.val = 159) (aligned : s.spAligned = true) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  change i < 208 at hi
  change i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 at within
  rcases within with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,PeerRelease.ARM64.permitted,instructions,aligned,address,r64,evalAddrMode,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals first | exact h | exact h.2 | trivial


end Libp2p.YamuxEmit.ARM64
