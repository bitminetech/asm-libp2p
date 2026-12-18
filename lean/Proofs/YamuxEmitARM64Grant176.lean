import Proofs.YamuxEmitARM64Effects
import Models.YamuxEmitARM64Segments

namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem allowed.grantAt176 (s : State) (i : Fin 208) (within : i.val = 176 ∨ i.val = 177 ∨ i.val = 178 ∨ i.val = 179 ∨ i.val = 180 ∨ i.val = 181 ∨ i.val = 182 ∨ i.val = 183 ∨ i.val = 184 ∨ i.val = 185 ∨ i.val = 186 ∨ i.val = 187 ∨ i.val = 188 ∨ i.val = 189 ∨ i.val = 190 ∨ i.val = 191) (aligned : s.spAligned = true) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  change i < 208 at hi
  change i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 ∨ i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 at within
  rcases within with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,PeerRelease.ARM64.permitted,instructions,aligned,address,r64,evalAddrMode,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals first | exact h | exact h.2 | trivial


end Libp2p.YamuxEmit.ARM64
