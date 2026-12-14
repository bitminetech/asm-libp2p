import Proofs.QEvDropARM64Reference

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open Copy.ARM64 (Event)

private theorem copy_single {base : Addr} {s a : State} {event : Event}
    (run : Copy.ARM64.Observed base [event] s a) :
    ∃ i : Copy.ARM64.Site, s.pc = Copy.ARM64.sitePC base i ∧
      (Copy.ARM64.program base).fetchMem s.mem s.pc = some Copy.ARM64.instructions[i.val]! ∧
      a = (Copy.ARM64.program base).evalInst Copy.ARM64.instructions[i.val]! s ∧ event.1 = s.pc := by
  cases run with
  | @step before middle last i trail taken rest =>
    cases rest
    cases taken with
    | exec pc running fetched =>
      have bounds : i.val < Copy.ARM64.instructions.length := i.isLt
      have opcode : Copy.ARM64.instructions[i.val]! = Copy.ARM64.instructions[i.val]'bounds :=
        getElem!_pos (c := Copy.ARM64.instructions) (i := i.val) bounds
      exact ⟨i, pc, by rw [opcode]; exact fetched, by rw [opcode]; rfl, rfl⟩

private theorem caller_site {base : Addr} (i : Fin 31) : Span base 124 (site base i.val) :=
  ⟨4 * i.val, by have := i.isLt; omega, rfl⟩

theorem Step.event_pc {base s t event} (step : Step base s t event) : event.1 = s.pc := by
  cases step with
  | caller => rfl
  | copy _ run =>
    obtain ⟨_, _, _, _, location⟩ := copy_single run
    exact location

private theorem Step.deterministic {base s a b e f} (separate : Disjoint base 124 (callee base) 184)
    (first : Step base s a e) (second : Step base s b f) : a = b := by
  cases first with
  | caller i _ ipc ifetch ig =>
    cases second with
    | caller j _ jpc jfetch jg =>
      rw [Option.some.inj (ifetch.symm.trans jfetch)]
    | copy bound run =>
      obtain ⟨_, _, _, _, loc⟩ := copy_single run
      exact False.elim (separate _ (ipc ▸ caller_site i) (loc ▸ bound))
  | copy bound run =>
    obtain ⟨i, ipc, ifetch, result, location⟩ := copy_single run
    cases second with
    | caller j _ jpc jfetch jg =>
      exact False.elim (separate _ (jpc ▸ caller_site j) (location ▸ bound))
    | copy _ next =>
      obtain ⟨j, _, jfetch, result', _⟩ := copy_single next
      rw [result, result', Option.some.inj (ifetch.symm.trans jfetch)]

theorem Retires.deterministic {base s t final trace} (separate : Disjoint base 124 (callee base) 184)
    (a : Retires base trace s t) (b : Retires base trace s final) : t = final := by
  induction a generalizing final with
  | done => cases b; rfl
  | next action tail ih =>
    cases b with
    | next actual rest =>
      have same :=  action.deterministic separate actual
      cases same
      exact ih rest

private theorem Retires.events_inside {base s t trace}
    (run : Retires base trace s t) :
    ∀ event ∈ trace, Span base 124 event.1 ∨ Span (callee base) 184 event.1 := by
  induction run with
  | done => simp
  | next step _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | tail
    · cases step with
      | caller i _ pc _ _ =>
        have siteHere := caller_site (base := base) i
        exact Or.inl (by change Span base 124 _; simpa only [observed, pc] using siteHere)
      | copy bound _ => exact Or.inr bound
    · exact ih event tail

theorem Retires.fetch_bytes_inside {base s t trace}
    (run : Retires base trace s t) :
    ∀ event ∈ trace, ∀ j : Fin 4,
      Span base 124 (event.1 + BitVec.ofNat 64 j.val) ∨
      Span (callee base) 184 (event.1 + BitVec.ofNat 64 j.val) := by
  induction run with
  | done => simp
  | next step _ ih =>
    intro event member j
    rcases List.mem_cons.mp member with rfl | tail
    · cases step with
      | caller i _ pc _ _ =>
        apply Or.inl
        change Span base 124 (_ + _)
        simp only [observed, pc]
        exact MplexHeader.subspan (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
          ⟨j.val, j.isLt, rfl⟩
      | copy _ nested =>
        obtain ⟨i, pc, _, _, atPC⟩ := copy_single nested
        apply Or.inr
        rw [atPC, pc]
        exact MplexHeader.subspan (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
          ⟨j.val, j.isLt, rfl⟩
    · exact ih event tail j

theorem reference_claim : ReferenceClaim := by
  intro base s records accepted entry
  obtain ⟨t, run, result⟩ := serial_reference entry
  exact ⟨t, run, result, retained_wellFormed records accepted entry.valid⟩

theorem termination_claim : TerminationClaim := by
  intro base s records accepted entry
  obtain ⟨t, run, pc, _⟩ := full_serial entry
  refine ⟨t, run, pc, ?_, ?_, ?_⟩
  · intro event member same
    have location := run.events_inside event member
    rw [same] at location
    exact location.elim entry.returnOutside.1 entry.returnOutside.2
  · intro other proof
    exact proof.deterministic entry.imagesApart run
  · exact trace_bound base s records accepted entry.valid

theorem public_trace_claim : PublicTraceClaim := by
  intro base s t records others accepted left right state input stack sizes
  obtain ⟨finalLeft, leftRun, _⟩ := full_serial left
  obtain ⟨finalRight, rightRun, _⟩ := full_serial right
  exact ⟨finalLeft, finalRight, leftRun, rightRun, trace_depends_on_lengths state input stack sizes⟩

end Libp2p.QEvDrop.ARM64
