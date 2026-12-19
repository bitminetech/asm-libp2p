import Proofs.CheckEventARM64Steps
import Models.CheckEventARM64Contract

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 120000000
set_option linter.unusedSimpArgs false

theorem allowed.grantAt8 (s : State) (i : Fin 314) (h : allowed s i.val) (range : 288 ≤ i.val ∧ i.val < 314) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  change i < 314 at hi
  change 288 ≤ i ∧ i < 314 at range
  have idx : i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 ∨ i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 ∨ i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 ∨ i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,extendVal,PeerRelease.ARM64.permitted,instructions,address,r64,evalAddrMode,AddrMode.baseReg,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals first | exact h | exact h.2 | trivial


end Libp2p.CheckEvent.ARM64
