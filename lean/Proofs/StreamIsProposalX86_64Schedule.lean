import Proofs.StreamIsProposalX86_64Locality

namespace Libp2p.StreamIsProposal.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation StateEq applyStateWrites applyStateWrites_append)

theorem writes_agree (s : Cpu) (writes : List Peer) : applyWrites s writes = applyStateWrites s writes := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih {s with mem := s.mem.write w.1 w.2}

theorem FirstReturn.patches {rights : Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn rights base stop s events t) (writes : List Peer)
    (code : ∀ w ∈ writes, SparesImage base w) (data : ∀ w ∈ writes, ∀ e ∈ events, Spares w e) :
    ∃ t', FirstReturn rights base stop (applyWrites s writes) events t' ∧ StateEq (applyWrites t writes) t' := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl t⟩
  | cons w later ih =>
    obtain ⟨a, patched, related⟩ :=
      run.patch (code w List.mem_cons_self) (data w List.mem_cons_self)
        (s' := {s with mem := s.mem.write w.1 w.2}) ⟨rfl, fun _ => rfl⟩
    obtain ⟨t', laterRun, same⟩ := ih patched (fun p h => code p (List.mem_cons_of_mem _ h))
      (fun p h => data p (List.mem_cons_of_mem _ h))
    have stable : StateEq {t with mem := t.mem.write w.1 w.2} a := related
    exact ⟨t', laterRun, (by
      change StateEq (applyWrites {t with mem := t.mem.write w.1 w.2} later) t'
      simp only [writes_agree] at *
      exact (stable.writes later).trans same)⟩

theorem FirstReturn.schedule {rights : Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn rights base stop s events t) (slots : List (List Peer))
    (number : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, SparesImage base w)
    (data : ∀ w ∈ slots.flatten, ∀ e ∈ events, Spares w e) :
    ∃ t', Scheduled rights base stop slots events s t' ∧ StateEq (applyWrites t slots.flatten) t' := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done _ ret =>
      cases slots with
      | nil => simp at number
      | cons last later =>
        have noLater : later = [] := List.length_eq_zero_iff.mp (by simpa using number)
        subst later
        exact ⟨_, .done _ last ret, by simpa using StateEq.refl (applyWrites s last)⟩
  | cons e rest ih =>
    cases slots with
    | nil => simp at number
    | cons first later =>
      have firstCode (w : Peer) (member : w ∈ first) := code w (by simp [member])
      have firstData (w : Peer) (member : w ∈ first) := data w (by simp [member])
      obtain ⟨a, patched, frame⟩ := run.patches first firstCode firstData
      cases patched with
      | @next u _ events i before live fetched grant exec remaining =>
        have laterLength : later.length = rest.length + 1 := by simpa using number
        obtain ⟨t', scheduled, related⟩ := ih remaining later laterLength
          (fun w h => code w (by simp [h]))
          (fun w h o ho => data w (by simp [h]) o (List.mem_cons_of_mem _ ho))
        refine ⟨t', .next i rfl live before fetched grant exec scheduled, ?_⟩
        simp only [writes_agree] at frame related ⊢
        simpa only [List.flatten_cons, applyStateWrites_append] using
          (frame.writes later.flatten).trans related

end Libp2p.StreamIsProposal.X86_64
