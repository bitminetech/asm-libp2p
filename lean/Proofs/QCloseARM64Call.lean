import Requirements.QCloseARM64
import Proofs.QEventARM64Equal

namespace Libp2p.QClose.ARM64

open Arm64
open MplexHeader (Span)
open QEvent.ARM64 (x1 x2)

set_option linter.unusedSimpArgs false

theorem append {base : Addr} {a b c : State} {headTrace rest : List Access}
    (first : Retires base headTrace a b) (last : Retires base rest b c) :
    Retires base (headTrace ++ rest) a c := by
  induction first with
  | done => exact last
  | next step _ ih => exact .next step (ih last)

private theorem lift_reservation {base : Addr} {s t : State} {trace : List QEvent.ARM64.Access}
    (run : QEvent.ARM64.Retires (QEvent.ARM64.program (callee base)) trace s t)
    (inside : ∀ e ∈ trace, Span (callee base) 84 e.1) :
    Retires base (trace.map leafAccess) s t := by
  induction run with
  | done => exact .done _
  | next step run ih =>
    exact .next (.callee (inside _ (by simp)) step)
      (ih fun e member => inside e (List.mem_cons_of_mem _ member))

private theorem reservation_path_bounds (q : QEvent.Reservation) {i : Nat}
    (member : i ∈ QEvent.ARM64.path q) : 4 * i < 84 := by
  by_cases fits : q.enough <;>
    simp [QEvent.ARM64.path, fits, List.mem_append, List.mem_map] at member <;> omega

theorem reservation_trace {base : Addr} {s ready : State} {q : Input}
    (atState : ready.readReg64 .x0 = events s)
    (atKind : ready.readReg64 x1 = slot s 2)
    (atOutput : ready.readReg64 x2 = slot s 4) :
    (QEvent.ARM64.callTrace (callee base) ready (reservation q)).map leafAccess =
      leafTrace base s q := by
  unfold QEvent.ARM64.callTrace leafTrace
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, leafAccess, QEvent.ARM64.eventAt, QEvent.ARM64.inputAddr,
    QEvent.ARM64.outputAddr, QEvent.ARM64.stateAddr, QEvent.ARM64.appendAddress,
    queueWord, atState, atOutput, atKind]
  have slotNext : slot s 2 + 8#64 = slot s 3 := by simp [slot, BitVec.add_assoc]
  simp only [slotNext, BitVec.add_zero]
  split <;> try rfl
  · change (_, [(slot s 2 + 8#64, 8, false)]) = (_, [(slot s 3, 8, false)])
    rw [slotNext]
  · split <;> first | contradiction | rfl

theorem reservation_status (q : Input) (layout : QRoom.EventListCapacity q.header) :
    QEvent.status (reservation q) = status q := by
  simp [QEvent.status, status, reservation_fits q layout]

theorem reserve_linked {base : Addr} {s ready : State} {q : Input}
    (entry : QEvent.ARM64.Entry (callee base) ready (reservation q))
    (atState : ready.readReg64 .x0 = events s)
    (atKind : ready.readReg64 x1 = slot s 2)
    (atOutput : ready.readReg64 x2 = slot s 4)
    (link : ready.readReg64 .lr = resume base) :
    ∃ returned, Retires base (leafTrace base s q) ready returned ∧
      returned.pc = resume base ∧ returned.sp = ready.sp ∧
      returned.readReg64 .x0 = status q ∧
      returned.mem = QEvent.ARM64.referenceMemory ready (reservation q) ∧
      returned.status = ready.status ∧
      (∀ i : BitVec 5, i ∉ [0#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] →
        returned.readReg64 (.gpr i) = ready.readReg64 (.gpr i)) ∧
      returned.trace = ready.trace ∧ VarintLength.ARM64.ambient returned = VarintLength.ARM64.ambient ready := by
  obtain ⟨value, run, result, memory⟩ := QEvent.ARM64.equal.reference _ _ _ entry
  obtain ⟨abi, abiRun, returnPC, returnSP, live, keep⟩ := QEvent.ARM64.equal.abi _ _ _ entry
  obtain ⟨effects, effectsRun, trace, ambient⟩ := QEvent.ARM64.equal.effects _ _ _ entry
  obtain ⟨finish, _, _, _, unique, _⟩ := QEvent.ARM64.equal.termination _ _ _ entry
  have toSteps {final : State} (r : QEvent.ARM64.Run (callee base) ready (reservation q) final) :
      VarintLength.ARM64.StepsN (QEvent.ARM64.program (callee base))
        (QEvent.ARM64.path (reservation q)).length ready final := by
    have steps {a b : State} {es : List QEvent.ARM64.Access}
        (r : QEvent.ARM64.Retires (QEvent.ARM64.program (callee base)) es a b) :
        VarintLength.ARM64.StepsN (QEvent.ARM64.program (callee base)) es.length a b := by
      induction r with
      | done => exact .refl _
      | next one _ ih =>
        cases one with
        | exec live fetched _ _ => exact .step (.exec live fetched) ih
    simpa [QEvent.ARM64.callTrace] using steps r
  have valueEq := unique value (toSteps run)
  have abiEq := unique abi (toSteps abiRun)
  have same : abi = value := abiEq.trans valueEq.symm
  have effectSame := (unique effects (toSteps effectsRun)).trans valueEq.symm
  rw [same] at returnPC returnSP live keep
  rw [effectSame] at trace ambient
  refine ⟨value, ?_, returnPC.trans link, returnSP, ?_, memory, live, keep, trace, ambient⟩
  · rw [← reservation_trace atState atKind atOutput]
    apply lift_reservation run
    intro e included
    obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp included
    exact ⟨4 * i, reservation_path_bounds _ onPath, rfl⟩
  · exact result.trans (reservation_status q entry.layout.1)

theorem finish_memory {s ready : State} {q : Input}
    (layout : QRoom.EventListCapacity q.header)
    (atState : ready.readReg64 .x0 = events s)
    (atOutput : ready.readReg64 x2 = slot s 4)
    (prepared : ready.mem = stackWrites s q s.mem) :
    let reserved := QEvent.ARM64.referenceMemory ready (reservation q)
    (if q.fits then reserved.write64
      (queueWord s (QRoom.headerBytes + q.header.count.toNat + 16)) q.connection
    else reserved) = finalMemory s q := by
  have capacity := reservation_fits q layout
  by_cases fits : q.fits
  · have yes := capacity.mpr fits
    dsimp only
    simp only [fits, yes, if_true, finalMemory, reference, QEvent.ARM64.referenceMemory,
      QEvent.reference, QEvent.ARM64.applyChange, QEvent.ARM64.stateAddr, QEvent.ARM64.outputAddr,
      reservation_last, queueWord, prepared, atState, atOutput]
    rfl
  · have no : ¬ (reservation q).enough := fun h => fits (capacity.mp h)
    dsimp only
    simp only [fits, no, if_false, finalMemory, reference, QEvent.ARM64.referenceMemory,
      QEvent.reference, prepared]

end Libp2p.QClose.ARM64
