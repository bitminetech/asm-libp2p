import Proofs.MuxErrorARM64Steps
import Models.MuxErrorARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 100000
set_option maxHeartbeats 120000000
set_option linter.unusedSimpArgs false

theorem allowed.grantAt0 (s : State) (i : Fin 11) (h : allowed s i.val) (range : 0 ≤ i.val ∧ i.val < 11) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  change i < 11 at hi
  change 0 ≤ i ∧ i < 11 at range
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,extendVal,PeerRelease.ARM64.permitted,instructions,address,r64,evalAddrMode,AddrMode.baseReg,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals first | exact h | exact h.2 | trivial


end Libp2p.MuxError.ARM64
