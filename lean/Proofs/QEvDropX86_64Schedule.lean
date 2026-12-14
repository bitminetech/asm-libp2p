import Proofs.QEvDropX86_64Locality

namespace Libp2p.QEvDrop.X86_64

open X86
open VarintLength.X86_64 (RelatedPatch StateEq applyStateWrites)


theorem Retires.patch {base : Val} {s t u : Cpu} {events : List VarintPut.X86_64.Observation} {a : Val} {b : BitVec 8}
    (run : Retires base events s t) (related : RelatedPatch s u a b)
    (code : CodeSafe base a) (safe : ∀ e ∈ events, Spared e a) :
    ∃ final, Retires base events u final ∧ RelatedPatch t final a b := by
  induction run generalizing u with
  | done => exact ⟨u, .done, related⟩
  | next step rest ih =>
    obtain ⟨next, edge, agree⟩ := step.patch related code (safe _ List.mem_cons_self)
    obtain ⟨final, later, result⟩ := ih agree (fun e mem => safe e (List.mem_cons_of_mem _ mem))
    exact ⟨final, .next edge later, result⟩

theorem Retires.patches {base : Val} {s t : Cpu} {events : List VarintPut.X86_64.Observation}
    (run : Retires base events s t) (writes : List (Val × BitVec 8))
    (safe : ∀ w ∈ writes, CodeSafe base w.1 ∧ ∀ e ∈ events, Spared e w.1) :
    ∃ final, Retires base events (applyStateWrites s writes) final ∧
      StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl _⟩
  | cons w rest ih =>
    obtain ⟨next, steps, same⟩ := run.patch (u := {s with mem := s.mem.write w.1 w.2})
      (a := w.1) (b := w.2) ⟨rfl, fun _ => rfl⟩ (safe w List.mem_cons_self).1 (safe w List.mem_cons_self).2
    obtain ⟨later, replay, replayEq⟩ := ih steps (fun k member => safe k (List.mem_cons_of_mem _ member))
    have middleEq : StateEq {t with mem := t.mem.write w.1 w.2} next := same
    exact ⟨later, replay, (middleEq.writes rest).trans replayEq⟩

theorem Retires.schedule {base : Val} {s t : Cpu} {events : List VarintPut.X86_64.Observation}
    (run : Retires base events s t) (slots : List (List (Val × BitVec 8)))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, CodeSafe base w.1 ∧ ∀ e ∈ events, Spared e w.1) :
    ∃ final, Interleaves base s events slots final ∧ StateEq (applyStateWrites t slots.flatten) final := by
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
      exact ⟨applyStateWrites _ before, .done _ _, StateEq.refl _⟩
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons writes rest =>
      have batch : ∀ w ∈ writes, CodeSafe base w.1 ∧ ∀ a ∈ e :: tail, Spared a w.1 :=
        fun w mem => allowed w (by simp [mem])
      obtain ⟨patched, steps, patchedEq⟩ := run.patches writes batch
      cases steps with
      | next step later =>
        have tailLength : rest.length = tail.length + 1 := by simpa using length
        have peerTail : ∀ w ∈ rest.flatten, CodeSafe base w.1 ∧ ∀ a ∈ tail, Spared a w.1 := by
          intro w mem
          have h := allowed w (by simp [mem])
          exact ⟨h.1, fun a aMem => h.2 a (List.mem_cons_of_mem _ aMem)⟩
        obtain ⟨final, sched, finalEq⟩ := ih later rest tailLength peerTail
        refine ⟨final, .cpu step sched, ?_⟩
        rw [List.flatten_cons, VarintLength.X86_64.applyStateWrites_append]
        exact (patchedEq.writes _).trans finalEq

theorem concurrencyClaim : ConcurrencyClaim := by
  intro base s records accepted e slots size safe
  obtain ⟨t, run, _, result⟩ := serial e
  refine ⟨t, run, result, Retires.schedule run slots size ?_⟩
  intro w member
  obtain ⟨wrapper, inner, stack, input, state⟩ := safe w member
  refine ⟨⟨wrapper, inner⟩, ?_⟩
  intro o mem
  have bounds := allowed e o mem
  constructor
  · intro p n hr i hi eq
    have inside := bounds.1 p n hr i hi
    change p + BitVec.ofNat 64 i = w.1 at eq
    rw [eq] at inside
    exact inside.elim stack (fun data => data.elim input state)
  · intro p n hw i hi eq
    have inside := bounds.2 p n hw i hi
    change w.1 = p + BitVec.ofNat 64 i at eq
    rw [← eq] at inside
    rcases inside with ⟨k,hk,he⟩ | header | body
    · exact stack ⟨k, by omega, he⟩
    · exact state (state_count s _ header)
    · have bound := (retained_wellFormed records accepted e.valid).1
      exact state (MplexHeader.subspan (offset := 24) (size := byteCount (remaining records accepted))
        (by unfold partOffset; omega) body)

end Libp2p.QEvDrop.X86_64
