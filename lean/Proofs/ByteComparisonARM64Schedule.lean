import Proofs.ByteComparisonARM64Locality

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append)
open Copy.ARM64 (Peer Spares)

inductive ObservedStep (base : Address) : Event → State → State → Prop where
  | wrapper {i s t} : step base i s t → ObservedStep base (s.pc, accessAt s i) s t
  | callee {i s t} : ByteEquality.ARM64.StepAt (callee base) i s t →
      ObservedStep base (s.pc, ByteEquality.ARM64.accessAt s i) s t

inductive Path (base : Address) : List Event → State → State → Prop where
  | done (s : State) : Path base [] s s
  | next {e es s t u} : ObservedStep base e s t → Path base es t u → Path base (e :: es) s u

inductive Scheduled (base : Address) : List (List Peer) → List Event → State → State → Prop where
  | done (s : State) (last : List Peer) : Scheduled base [last] [] s (applyStateWrites s last)
  | next (first : List Peer) {s t u e es later} :
      ObservedStep base e (applyStateWrites s first) t → Scheduled base later es t u →
      Scheduled base (first :: later) (e :: es) s u

private theorem calleePath {base : Address} {sites es s t u}
    (run : ByteEquality.ARM64.Run (callee base) sites es s t)
    {rest : List Event} (tail : Path base rest t u) : Path base (es ++ rest) s u := by
  induction run with
  | done => exact tail
  | step one _ ih => exact .next (.callee one) (ih tail)

theorem Run.path {base : Address} {events s t} (run : Run base events s t) : Path base events s t := by
  induction run with
  | done => exact .done _
  | wrapper head _ ih => exact .next (.wrapper head) ih
  | callee inner _ ih => exact calleePath inner ih

private theorem wrapperStep_patch {base : Address} {s t : State} {i : Site}
    (one : step base i s t) {peer : Address} (v : BitVec 8)
    (away : Spares peer (s.pc, accessAt s i)) :
    step base i (patchState s peer v) (patchState t peer v) := by
  obtain ⟨pc, live, fetched, substT⟩ := one
  have stable := ByteEquality.ARM64.fetchPatch base s peer v away.1
  have effect := local_instruction base s i peer v away.2
  rw [getElem!_pos instructions i.val i.isLt] at effect
  exact ⟨pc, live, stable.trans fetched, by rw [substT, effect]⟩

theorem ObservedStep.patch {base : Address} {e s t} (one : ObservedStep base e s t)
    {peer : Address} (v : BitVec 8) (away : Spares peer e) :
    ObservedStep base e (patchState s peer v) (patchState t peer v) := by
  cases one with
  | @wrapper i _ _ raw =>
    have same : accessAt (patchState s peer v) i = accessAt s i := by
      unfold accessAt
      split <;> rfl
    have made := ObservedStep.wrapper (wrapperStep_patch raw v away)
    rw [same] at made
    exact made
  | @callee i _ _ raw =>
    have same : ByteEquality.ARM64.accessAt (patchState s peer v) i = ByteEquality.ARM64.accessAt s i := by
      unfold ByteEquality.ARM64.accessAt
      split <;> rfl
    have made := ObservedStep.callee (raw.patch ByteEquality.ARM64.evalPatch peer v away)
    rw [same] at made
    exact made

theorem Path.patch {base : Address} {events s t} (run : Path base events s t)
    {peer : Address} (v : BitVec 8) (away : ∀ e ∈ events, Spares peer e) :
    Path base events (patchState s peer v) (patchState t peer v) := by
  induction run with
  | done => exact .done _
  | next one _ ih =>
    exact .next (one.patch v (away _ List.mem_cons_self))
      (ih fun e member => away e (List.mem_cons_of_mem _ member))

theorem Path.patches {base : Address} {events s t} (run : Path base events s t) (writes : List Peer)
    (away : ∀ w ∈ writes, ∀ e ∈ events, Spares w.1 e) :
    Path base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w ws ih =>
    exact ih (run.patch w.2 (away w List.mem_cons_self))
      (fun x member => away x (List.mem_cons_of_mem _ member))

theorem Path.schedule {base : Address} {events s t} (run : Path base events s t)
    (slots : List (List Peer)) (size : slots.length = events.length + 1)
    (away : ∀ w ∈ slots.flatten, ∀ e ∈ events, Spares w.1 e) :
    Scheduled base slots events s (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at size
    | cons first tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using size)
      subst tail
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using
        (Scheduled.done (base := base) s first)
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have firstAway : ∀ w ∈ first, ∀ e ∈ event :: rest, Spares w.1 e := by
        intro w member
        exact away w (by simp [member])
      have laterAway : ∀ w ∈ later.flatten, ∀ e ∈ rest, Spares w.1 e := by
        intro w member e eMember
        exact away w (by simp [member]) e (List.mem_cons_of_mem _ eMember)
      have replay := run.patches first firstAway
      cases replay with
      | next actual tail =>
        have laterSteps := ih tail later (by simpa using size) laterAway
        simpa only [List.flatten_cons, applyStateWrites_append] using
          (Scheduled.next first actual laterSteps)

theorem invocation_schedule {base : Address} {s : State} (entry : Entry base s)
    (slots : List (List Peer)) (size : slots.length = (invocationEvents base s).length + 1)
    (away : ∀ w ∈ slots.flatten, ∀ e ∈ invocationEvents base s, Spares w.1 e) :
    ∃ t, Run base (invocationEvents base s) s t ∧
      Scheduled base slots (invocationEvents base s) s (applyStateWrites t slots.flatten) ∧
      t.pc = s.readReg64 .lr ∧ t.mem = outputMemory s (outcome s) ∧
      t.readReg64 .x0 = statusWord (outcome s) := by
  obtain ⟨t, run, _, ret, _, _, _, _, mem, status⟩ := invocation entry
  exact ⟨t, run, run.path.schedule slots size away, ret, mem, status⟩

#print axioms invocation_schedule

end Libp2p.ByteComparison.ARM64
