import Proofs.YamuxEmitARM64Effects
import Models.YamuxEmitARM64Segments

namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem allowed.grantAt192 (s : State) (i : Fin 208) (within : i.val = 192 ∨ i.val = 193 ∨ i.val = 194 ∨ i.val = 195 ∨ i.val = 196 ∨ i.val = 197 ∨ i.val = 198 ∨ i.val = 199 ∨ i.val = 200 ∨ i.val = 201 ∨ i.val = 202 ∨ i.val = 203 ∨ i.val = 204 ∨ i.val = 205 ∨ i.val = 206 ∨ i.val = 207) (aligned : s.spAligned = true) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  change i < 208 at hi
  change i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 at within
  rcases within with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,PeerRelease.ARM64.permitted,instructions,aligned,address,r64,evalAddrMode,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals first | exact h | exact h.2 | trivial


end Libp2p.YamuxEmit.ARM64
