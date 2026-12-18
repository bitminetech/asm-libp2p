import Proofs.MplexEmitARM64Effects
import Models.MplexEmitARM64Segments

namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem allowed.grantAt96 (s : State) (i : Fin 142) (within : i.val = 96 ∨ i.val = 97 ∨ i.val = 98 ∨ i.val = 99 ∨ i.val = 100 ∨ i.val = 101 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 105 ∨ i.val = 106 ∨ i.val = 107 ∨ i.val = 108 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 111) (_aligned : s.spAligned = true) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  change i < 142 at hi
  change i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 at within
  rcases within with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,PeerRelease.ARM64.permitted,instructions,_aligned,address,r64,evalAddrMode,extendVal,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals first | exact h | exact h.2 | trivial


end Libp2p.MplexEmit.ARM64
