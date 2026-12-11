import Proofs.CopyARM64Locality

namespace Libp2p.Copy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append)

abbrev Peer := Word × BitVec 8

def Spares (peer : Word) (event : Event) : Prop :=
  (∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ peer) ∧
    ∀ access ∈ event.2, disjoint peer access

theorem fetchPatch (base : Word) (s : State) (peer : Word) (value : BitVec 8)
    (away : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ peer) :
    (program base).fetchMem (patchState s peer value).mem (patchState s peer value).pc =
      (program base).fetchMem s.mem s.pc :=
  Libp2p.VarintLength.ARM64.fetch_patch base s peer value away

theorem StepAt.patch {base : Word} {s t : State} {site : Site}
    (one : StepAt (program base) base site s t) (peer : Word) (value : BitVec 8)
    (away : Spares peer (s.pc, accessAt s site)) :
    StepAt (program base) base site (patchState s peer value) (patchState t peer value) := by
  cases one with
  | exec pc live fetched =>
    have stable := fetchPatch base s peer value away.1
    have effect := evalPatch base s site peer value away.2
    rw [getElem!_pos instructions site.val (show site.val < instructions.length from site.isLt)] at effect
    exact effect ▸ (StepAt.exec (p := program base) pc live (stable.trans fetched))

theorem Observed.patch {base : Word} {s t : State} {events : List Event}
    (run : Observed base events s t) (peer : Word) (value : BitVec 8)
    (away : ∀ event ∈ events, Spares peer event) :
    Observed base events (patchState s peer value) (patchState t peer value) := by
  induction run with
  | done => exact .done _
  | @step start mid final site rest one _ ih =>
    have next := one.patch peer value (away _ List.mem_cons_self)
    have tail := ih (fun event member => away event (List.mem_cons_of_mem _ member))
    have made := Observed.step next tail
    change Observed base ((start.pc, accessAt (patchState start peer value) site) :: rest) _ _ at made
    rw [dataAddrStable] at made
    exact made

theorem Observed.patches {base : Word} {s t : State} {events : List Event}
    (run : Observed base events s t) (writes : List Peer)
    (away : ∀ w ∈ writes, ∀ event ∈ events, Spares w.1 event) :
    Observed base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    change Observed base events (applyStateWrites (patchState s w.1 w.2) rest)
      (applyStateWrites (patchState t w.1 w.2) rest)
    exact ih (run.patch w.1 w.2 (away w List.mem_cons_self))
      (fun v member => away v (List.mem_cons_of_mem _ member))

/-- A schedule assigns a chronologically ordered group to every boundary,
including the boundary after return. Every CPU step still fetches from memory. -/
inductive Scheduled (base : Word) : List (List Peer) → List Event → State → State → Prop where
  | done (s : State) (last : List Peer) : Scheduled base [last] [] s (applyStateWrites s last)
  | cpu {s t final site slots events} (before : List Peer)
      (step : StepAt (program base) base site (applyStateWrites s before) t)
      (after : Scheduled base slots events t final) :
      Scheduled base (before :: slots)
        (((applyStateWrites s before).pc, accessAt (applyStateWrites s before) site) :: events) s final

theorem Observed.schedule {base : Word} {s t : State} {events : List Event}
    (run : Observed base events s t) (slots : List (List Peer)) (size : slots.length = events.length + 1)
    (away : ∀ w ∈ slots.flatten, ∀ event ∈ events, Spares w.1 event) :
    Scheduled base slots events s (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done _ =>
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
      have laterSize : later.length = rest.length + 1 := by simpa using size
      have firstAway : ∀ w ∈ first, ∀ e ∈ event :: rest, Spares w.1 e := by
        intro w member
        exact away w (by simp [member])
      have laterAway : ∀ w ∈ later.flatten, ∀ e ∈ rest, Spares w.1 e := by
        intro w member e eMember
        exact away w (by simp [member]) e (List.mem_cons_of_mem _ eMember)
      have replay := run.patches first firstAway
      cases replay with
      | step actual tail =>
        have laterSteps := ih tail later laterSize laterAway
        have combined := Scheduled.cpu first actual laterSteps
        simpa only [List.flatten_cons, applyStateWrites_append] using combined

end Libp2p.Copy.ARM64
