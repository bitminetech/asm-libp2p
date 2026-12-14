import Proofs.MsIsX86_64Locality

namespace Libp2p.MsIs.X86_64

open X86
open MplexHeader (Span)
open VarintPut.X86_64 (Observation)
open VarintLength.X86_64 (RelatedPatch StateEq applyStateWrites)

macro "comparePeer" : term => do
  let pre := Lean.Name.num `_private.Proofs.ByteComparisonX86_64Schedule 0
  pure (Lean.mkIdent (pre ++ `Libp2p.ByteComparison.X86_64.ObservedStep.patch))

private theorem fetchPatch {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (outside : ¬ Span base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (fun hit => outside ⟨i, List.mem_range.mp member, hit.symm⟩)]
  unfold fetch
  rw [pc, bytes]

private theorem observePatch (s : Cpu) (m : Mem) (i : Instr) :
    observe {s with mem := m} i = observe s i := by
  cases i with
  | mk op width => cases op <;> rfl

theorem Step.patch {base : Val} {s t p : Cpu} {e : Event} {a : Val} {b : BitVec 8}
    (one : Step base s t e) (related : RelatedPatch s p a b)
    (code : CodeSafe base a) (data : EventSafe e a) :
    ∃ q, Step base p q e ∧ RelatedPatch t q a b := by
  cases one with
  | wrapper operand =>
    cases operand with
    | site j live pc fetched =>
      have live' := (congrArg Cpu.ms related.1).trans live
      have pc' := (congrArg Cpu.rip related.1).trans pc
      have fetched' := (fetchPatch related code.1).trans fetched
      have observed : observe p instructions[j.val]! = observe s instructions[j.val]! :=
        (congrArg (fun x => observe x instructions[j.val]!) related.1).trans (observePatch _ _ _)
      exact ⟨_, observed ▸ .wrapper (.site j live' pc' fetched'),
        stepPatch j related live data⟩
  | compare operand =>
    obtain ⟨q, step, eq⟩ := comparePeer operand (w := (a, b)) code.2 data related
    exact ⟨q, .compare step, eq⟩

theorem Run.patch {base : Val} {s t u : Cpu} {events : List Event} {a : Val} {b : BitVec 8}
    (run : Run base events s t) (related : RelatedPatch s u a b)
    (code : CodeSafe base a) (safe : ∀ e ∈ events, EventSafe e a) :
    ∃ final, Run base events u final ∧ RelatedPatch t final a b := by
  induction run generalizing u with
  | done => exact ⟨u, .done _, related⟩
  | next step rest ih =>
    obtain ⟨next, edge, agree⟩ := step.patch related code (safe _ List.mem_cons_self)
    obtain ⟨final, later, result⟩ := ih agree (fun e mem => safe e (List.mem_cons_of_mem _ mem))
    exact ⟨final, .next edge later, result⟩

theorem Run.patches {base : Val} {s t : Cpu} {events : List Event}
    (run : Run base events s t) (writes : List (Val × BitVec 8))
    (safe : ∀ w ∈ writes, CodeSafe base w.1 ∧ ∀ e ∈ events, EventSafe e w.1) :
    ∃ final, Run base events (applyStateWrites s writes) final ∧
      StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl _⟩
  | cons w rest ih =>
    obtain ⟨next, steps, same⟩ := run.patch (u := {s with mem := s.mem.write w.1 w.2})
      (a := w.1) (b := w.2) ⟨rfl, fun _ => rfl⟩ (safe w List.mem_cons_self).1 (safe w List.mem_cons_self).2
    obtain ⟨later, replay, replayEq⟩ := ih steps (fun k member => safe k (List.mem_cons_of_mem _ member))
    have middleEq : StateEq {t with mem := t.mem.write w.1 w.2} next := same
    exact ⟨later, replay, (middleEq.writes rest).trans replayEq⟩

theorem Run.schedule {base : Val} {s t : Cpu} {events : List Event}
    (run : Run base events s t) (slots : List (List (Val × BitVec 8)))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, CodeSafe base w.1 ∧ ∀ e ∈ events, EventSafe e w.1) :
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
        rw [List.flatten_cons, VarintLength.X86_64.applyStateWrites_append]
        exact (patchedEq.writes _).trans finalEq

end Libp2p.MsIs.X86_64
