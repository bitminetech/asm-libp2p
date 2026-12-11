import Proofs.ByteEqualityARM64Bounds
import Proofs.VarintLengthARM64Concurrency
import Proofs.CopyARM64Locality

namespace Libp2p.ByteEquality.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append)
open Libp2p.Copy.ARM64 (Spares Peer disjoint)

def LocalStep : Prop :=
  ∀ (base : Address) (s : State) (site : Site) (peer : Address) (value : BitVec 8),
    (∀ access ∈ accessAt s site, disjoint peer access) →
    (program base).evalInst instructions[site.val]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[site.val]! s) peer value

inductive Scheduled (base : Address) :
    List (List Peer) → List Site → List Event → State → State → Prop where
  | done (s : State) (last : List Peer) :
      Scheduled base [last] [] [] s (applyStateWrites s last)
  | cpu (first : List Peer) {s t final : State} {i : Site} {sites events later} :
      StepAt base i (applyStateWrites s first) t →
      Scheduled base later sites events t final →
      Scheduled base (first :: later) (i :: sites)
        (((applyStateWrites s first).pc, accessAt (applyStateWrites s first) i) :: events) s final

theorem fetchPatch (base : Address) (s : State) (peer : Address) (value : BitVec 8)
    (away : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ peer) :
    (program base).fetchMem (patchState s peer value).mem (patchState s peer value).pc =
      (program base).fetchMem s.mem s.pc :=
  Libp2p.VarintLength.ARM64.fetch_patch base s peer value away

theorem StepAt.patch {base : Address} {s t : State} {site : Site}
    (localStep : LocalStep) (one : StepAt base site s t) (peer : Address) (value : BitVec 8)
    (away : Spares peer (s.pc, accessAt s site)) :
    StepAt base site (patchState s peer value) (patchState t peer value) := by
  cases one with
  | exec pc live fetched =>
    have stable := fetchPatch base s peer value away.1
    have effect := localStep base s site peer value away.2
    rw [getElem!_pos instructions site.val (show site.val < instructions.length from site.isLt)] at effect
    exact effect ▸ (StepAt.exec pc live (stable.trans fetched))

theorem Run.patch {base : Address} {s t : State} {events : List Event} {sites : List Site}
    (localStep : LocalStep) (run : Run base sites events s t) (peer : Address) (value : BitVec 8)
    (away : ∀ event ∈ events, Spares peer event) :
    Run base sites events (patchState s peer value) (patchState t peer value) := by
  induction run with
  | done => exact .done _
  | @step site sites rest start mid final one _ ih =>
    have next := one.patch localStep peer value (away _ List.mem_cons_self)
    have tail := ih (fun event member => away event (List.mem_cons_of_mem _ member))
    have made := Run.step next tail
    change Run base (site :: sites) ((start.pc, accessAt (patchState start peer value) site) :: rest) _ _ at made
    have same : accessAt (patchState start peer value) site = accessAt start site := by
      unfold accessAt
      split <;> rfl
    rw [same] at made
    exact made

theorem Run.patches {base : Address} {s t : State} {events : List Event} {sites : List Site}
    (localStep : LocalStep) (run : Run base sites events s t) (writes : List Peer)
    (away : ∀ w ∈ writes, ∀ event ∈ events, Spares w.1 event) :
    Run base sites events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    change Run base sites events (applyStateWrites (patchState s w.1 w.2) rest)
      (applyStateWrites (patchState t w.1 w.2) rest)
    exact ih (run.patch localStep w.1 w.2 (away w List.mem_cons_self))
      (fun v member => away v (List.mem_cons_of_mem _ member))

theorem Run.schedule {base : Address} {s t : State} {events : List Event} {sites : List Site}
    (localStep : LocalStep) (run : Run base sites events s t) (slots : List (List Peer)) (size : slots.length = events.length + 1)
    (away : ∀ w ∈ slots.flatten, ∀ event ∈ events, Spares w.1 event) :
    Scheduled base slots sites events s (applyStateWrites t slots.flatten) := by
  induction events generalizing sites s t slots with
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
      have replay := run.patches localStep first firstAway
      cases replay with
      | step actual tail =>
        have laterSteps := ih tail later laterSize laterAway
        have combined := Scheduled.cpu first actual laterSteps
        simpa only [List.flatten_cons, applyStateWrites_append] using combined

end Libp2p.ByteEquality.ARM64
