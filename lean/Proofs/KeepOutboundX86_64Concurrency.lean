import Proofs.KeepOutboundX86_64Patch

namespace Libp2p.KeepOutbound.X86_64

open X86
open VarintLength.X86_64 (RelatedPatch StateEq applyStateWrites applyStateWrites_append)

private theorem retires_patch {base : Val} {s t : Cpu} {events : List Event} (run : Retires base events s t)
    {a : Val} {b : BitVec 8} (code : CodeSafe base a)
    (data : ∀ event ∈ events, PeerSafe event a)
    (patched : Cpu) (related : RelatedPatch s patched a b) :
    ∃ final, Retires base events patched final ∧ RelatedPatch t final a b := by
  induction events generalizing s patched with
  | nil => cases run; exact ⟨patched, .done _, related⟩
  | cons e rest ih =>
    obtain ⟨_,current,tail⟩ := run.peel
    obtain ⟨after, executed, nextRelation⟩ := step_patch current related code (data _ List.mem_cons_self)
    obtain ⟨final, later, finalRelation⟩ := ih tail
      (fun e member => data e (List.mem_cons_of_mem _ member)) after nextRelation
    exact ⟨final, executed.cons later, finalRelation⟩

private theorem retires_patches {base : Val} {s t : Cpu} {events : List Event} (run : Retires base events s t)
    (writes : List PeerWrite) (code : ∀ w ∈ writes, CodeSafe base w.1)
    (data : ∀ w ∈ writes, ∀ e ∈ events, PeerSafe e w.1) :
    ∃ final, Retires base events (applyStateWrites s writes) final ∧
      StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl t⟩
  | cons w rest ih =>
    obtain ⟨mid, replay, related⟩ := retires_patch run (code w List.mem_cons_self)
      (data w List.mem_cons_self) {s with mem := s.mem.write w.1 w.2} ⟨rfl, fun _ => rfl⟩
    obtain ⟨final, later, same⟩ := ih replay
      (fun z member => code z (List.mem_cons_of_mem _ member))
      (fun z member => data z (List.mem_cons_of_mem _ member))
    have midEq : StateEq {t with mem := t.mem.write w.1 w.2} mid := related
    exact ⟨final, later, StateEq.trans (StateEq.writes midEq rest) same⟩

theorem Retires.schedule {base : Val} {s t : Cpu} {events : List Event} (run : Retires base events s t)
    (slots : List (List PeerWrite)) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, CodeSafe base w.1)
    (data : ∀ w ∈ slots.flatten, ∀ e ∈ events, PeerSafe e w.1) :
    ∃ final, Interleaves base s events slots final ∧ StateEq (applyStateWrites t slots.flatten) final := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => simp at size
      | cons first tail =>
        have tailNil : tail = [] := by
          cases tail with
          | nil => rfl
          | cons x xs => simp at size
        subst tail
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact ⟨applyStateWrites _ first, .done _ _, StateEq.refl _⟩
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have laterSize : later.length = rest.length + 1 := by simpa using size
      have firstCode : ∀ w ∈ first, CodeSafe base w.1 := by
        intro w member
        apply code w
        simp [member]
      have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, PeerSafe e w.1 := by
        intro w member
        apply data w
        simp [member]
      have laterCode : ∀ w ∈ later.flatten, CodeSafe base w.1 := by
        intro w member
        apply code w
        simp [member]
      have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, PeerSafe e w.1 := by
        intro w member e eMember
        apply data w <;> simp [member, eMember]
      obtain ⟨mid, replay, midEq⟩ := retires_patches run first firstCode firstData
      obtain ⟨_,firstStep,restSteps⟩ := replay.peel
      obtain ⟨final, scheduled, finalEq⟩ := ih restSteps later laterSize laterCode laterData
      have combined := StateEq.trans (StateEq.writes midEq later.flatten) finalEq
      exact ⟨final, .cpu (firstStep.cons (.done _)) scheduled, by
        simpa [List.flatten_cons, applyStateWrites_append] using combined⟩

end Libp2p.KeepOutbound.X86_64
