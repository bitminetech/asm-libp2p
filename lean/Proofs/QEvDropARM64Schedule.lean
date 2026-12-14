import Proofs.QEvDropARM64Locality

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span subspan)
open Copy.ARM64 (Event Spares)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append)

private theorem Retires.patch {base : Addr} {s t : State} {events : List Event}
    (run : Retires base events s t) (peer : Addr) (value : BitVec 8)
    (safe : ∀ e ∈ events, Spares peer e) :
    Retires base events (patchState s peer value) (patchState t peer value) := by
  induction run with
  | done => exact .done
  | next edge _ ih =>
    exact .next (edge.patch peer value (safe _ List.mem_cons_self))
      (ih (fun e mem => safe e (List.mem_cons_of_mem _ mem)))

private theorem Retires.patches {base : Addr} {s t : State} {events : List Event}
    (run : Retires base events s t) (writes : List PeerWrite)
    (safe : ∀ w ∈ writes, ∀ e ∈ events, Spares w.1 e) :
    Retires base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    exact ih (run.patch w.1 w.2 (safe w List.mem_cons_self))
      (fun k mem => safe k (List.mem_cons_of_mem _ mem))

private theorem Retires.schedule {base : Addr} {s t : State} {events : List Event}
    (run : Retires base events s t) (slots : List (List PeerWrite))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, ∀ e ∈ events, Spares w.1 e) :
    Interleaves base s events slots (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at length
    | cons trailing rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using length)
      subst rest
      simpa using Interleaves.done (base := base) _ trailing
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons first rest =>
      have batch : ∀ w ∈ first, ∀ e' ∈ e :: tail, Spares w.1 e' :=
        fun w hw e' hs => allowed w (by simp [hw]) e' hs
      have patches := run.patches first batch
      cases patches with
      | next step remaining =>
        rw [List.flatten_cons, applyStateWrites_append]
        exact .cpu step (ih remaining rest (by simpa using length) (fun w hw e' hs =>
          allowed w (by simp [hw]) e' (List.mem_cons_of_mem _ hs)))

theorem concurrency_claim : ConcurrencyClaim := by
  intro base s records accepted spec slots length safe
  obtain ⟨t, run, matchRef⟩ := serial_reference spec
  refine ⟨t, run, matchRef, run.schedule slots length ?_⟩
  intro w belongs e seen
  have away := (safe w belongs).2
  constructor
  · intro j eq
    have site := run.fetch_bytes_inside e seen j
    rw [eq] at site
    exact site.elim away.1 away.2.1
  · intro access touched i bounded same
    have permitted := trace_allowed spec e seen access touched ⟨i, bounded⟩
    rw [← same] at permitted
    rcases permitted with frame | other
    · exact away.2.2.1 frame
    · cases writes : access.write
      · simp only [writes, Bool.false_eq_true, if_false] at other
        exact other.elim away.2.2.2.1 away.2.2.2.2
      · simp only [writes, if_true] at other
        apply away.2.2.2.2
        rcases other with header | payload
        · exact subspan (offset := 16) (by decide) header
        · have capacityBound := spec.valid.1
          have totals := count_conservation records accepted
          have fits : 24 + retainedCount records accepted ≤ partOffset + capacity := by
            unfold partOffset retainedCount
            omega
          exact subspan (offset := 24) fits payload

end Libp2p.QEvDrop.ARM64
