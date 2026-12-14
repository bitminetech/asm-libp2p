import Proofs.FanoutClearTopicX86_64Locality

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open VarintLength.X86_64 (RelatedPatch StateEq)
open MplexHeader (Span)

theorem applyWrites_append (s : Cpu) (left right : List PeerWrite) :
    applyWrites s (left ++ right) = applyWrites (applyWrites s left) right := by
  simp [applyWrites, List.foldl_append]

theorem Retires.patch {base : Val} {s t u : Cpu} {events : List Event} {a : Val} {b : BitVec 8}
    (run : Retires base events s t) (related : RelatedPatch s u a b)
    (code : CodeSafe base a) (safe : ∀ e ∈ events, EventSafe e a) :
    ∃ final, Retires base events u final ∧ RelatedPatch t final a b := by
  induction run generalizing u with
  | done => exact ⟨u, .done _, related⟩
  | next step rest ih =>
    obtain ⟨next, edge, agree⟩ := step.patch related code (safe _ List.mem_cons_self)
    obtain ⟨final, later, result⟩ := ih agree (fun e mem => safe e (List.mem_cons_of_mem _ mem))
    exact ⟨final, .next edge later, result⟩

theorem Retires.patches {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) (writes : List (Val × BitVec 8))
    (safe : ∀ w ∈ writes, CodeSafe base w.1 ∧ ∀ e ∈ events, EventSafe e w.1) :
    ∃ final, Retires base events (applyWrites s writes) final ∧
      StateEq (applyWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl _⟩
  | cons w rest ih =>
    obtain ⟨next, steps, same⟩ := run.patch (u := {s with mem := s.mem.write w.1 w.2})
      (a := w.1) (b := w.2) ⟨rfl, fun _ => rfl⟩ (safe w List.mem_cons_self).1 (safe w List.mem_cons_self).2
    obtain ⟨later, replay, replayEq⟩ := ih steps (fun k member => safe k (List.mem_cons_of_mem _ member))
    have middleEq : StateEq {t with mem := t.mem.write w.1 w.2} next := same
    exact ⟨later, replay, (middleEq.writes rest).trans replayEq⟩

theorem Retires.schedule {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) (slots : List (List (Val × BitVec 8)))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, CodeSafe base w.1 ∧ ∀ e ∈ events, EventSafe e w.1) :
    ∃ final, Interleaves base events slots s final ∧ StateEq (applyWrites t slots.flatten) final := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at length
    | cons before later =>
      have tailNil : later = [] := by
        cases later with
        | nil => rfl
        | cons x xs => simp at length
      subst later
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact ⟨applyWrites _ before, .done _ _, StateEq.refl _⟩
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons writes rest =>
      have batch : ∀ w ∈ writes, CodeSafe base w.1 ∧ ∀ a ∈ e :: tail, EventSafe a w.1 :=
        fun w mem => allowed w (by simp [mem])
      obtain ⟨patched, steps, patchedEq⟩ := run.patches writes batch
      cases steps with
      | next step later =>
        have tailLength : rest.length = tail.length + 1 := by simpa using length
        have peerTail : ∀ w ∈ rest.flatten, CodeSafe base w.1 ∧ ∀ a ∈ tail, EventSafe a w.1 := by
          intro w mem
          have h := allowed w (by simp [mem])
          exact ⟨h.1, fun a aMem => h.2 a (List.mem_cons_of_mem _ aMem)⟩
        obtain ⟨final, sched, finalEq⟩ := ih later rest tailLength peerTail
        refine ⟨final, .cpu step sched, ?_⟩
        rw [List.flatten_cons, applyWrites_append]
        exact (patchedEq.writes _).trans finalEq

theorem writtenReads (s : Cpu) (writes : List PeerWrite) (a : Val)
    (safe : ∀ w ∈ writes, w.1 ≠ a) :
    (applyWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w tail ih =>
    change (applyWrites {s with mem := s.mem.write w.1 w.2} tail).mem.read a = _
    rw [ih _ (fun k seen => safe k (List.mem_cons_of_mem _ seen))]
    exact Mem.read_write_ne _ _ _ _ (safe w List.mem_cons_self).symm

theorem concurrency : ConcurrencyClaim := by
  intro base s e slots length safe
  obtain ⟨t, run, _⟩ := completeExecution e
  have every (w : PeerWrite) (seen : w ∈ slots.flatten) :
      CodeSafe base w.1 ∧ ∀ event ∈ fullTrace base s, EventSafe event w.1 := by
    have outside := safe w seen
    refine ⟨⟨fun h => outside (Or.inl h), fun h => outside (Or.inr (Or.inl h))⟩, ?_⟩
    intro event retired write ptr size used i fit hit
    obtain ⟨n, touched⟩ := traceData e retired used ⟨i,fit,hit.symm⟩
    exact outside (dataProtected e (n := n) touched)
  obtain ⟨u, sched, same⟩ := run.schedule slots length every
  refine ⟨t,u,run,sched,same, ?_⟩
  intro a covered
  exact (same.2 a).trans (writtenReads t _ a (fun w seen hit => safe w seen (hit.symm ▸ covered)))

end Libp2p.FanoutClearTopic.X86_64
