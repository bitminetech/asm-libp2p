import Requirements.QEventARM64Equal
import Proofs.QEventARM64
import Proofs.QEventARM64Concurrency

namespace Libp2p.QEvent.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites StepsN write64_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem path_bound (q : Reservation) {i : Nat} (member : i ∈ path q) : i < 21 := by
  by_cases fits : q.enough <;> simp [path, fits, List.mem_append, List.mem_map] at member <;> omega

private theorem writing_site (q : Reservation) {i : Nat} (member : i ∈ path q)
    (write : i = 11 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16) : q.enough := by
  by_cases h : q.enough
  · exact h
  · simp [path, h, List.mem_append] at member
    omega

private theorem state_byte (s : State) (q : Reservation) (offset n : Nat)
    (fits : offset + n ≤ q.header.size.toNat) (i : Fin n) :
    InState s q (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem wordInState (s : State) (q : Reservation) (offset : Nat)
    (fits : offset + 8 ≤ q.header.size.toNat) {a : Addr} :
    InWord a (stateAddr s offset) → InState s q a := by
  rintro ⟨i, rfl⟩
  exact state_byte s q offset 8 fits i

private theorem accesses (base : Addr) (s : State) (q : Reservation) (layout : q.Layout) (event : Access)
    (member : event ∈ callTrace base s q) (direction : Bool) (p : Addr) (width : Nat)
    (present : event.2 = some (direction, p, width)) (i : Fin width) :
    let a := p + BitVec.ofNat 64 i.val
    if direction then Writes s q a else InState s q a ∨ InInput s a := by
  obtain ⟨site, onPath, rfl⟩ := List.mem_map.mp member
  have header : 24 ≤ q.header.size.toNat := by have fit := layout.1.2.1; unfold QRoom.headerBytes at fit; omega
  dsimp only [eventAt] at present
  split at present
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr (.inl ⟨i, rfl⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr (.inr ⟨i, rfl⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s q 0 8 (by omega) i)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s q 16 8 (by omega) i)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact ⟨writing_site q onPath (.inl rfl), .inl ⟨i, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact ⟨writing_site q onPath (.inr (.inl rfl)), .inr (.inl ⟨i, rfl⟩)⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact ⟨writing_site q onPath (.inr (.inr (.inl rfl))), .inr (.inr (.inl ⟨i, rfl⟩))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact ⟨writing_site q onPath (.inr (.inr (.inr (.inl rfl)))), .inr (.inr (.inr (.inl ⟨i, rfl⟩)))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact ⟨writing_site q onPath (.inr (.inr (.inr (.inr (rfl))))), .inr (.inr (.inr (.inr (⟨i, rfl⟩))))⟩
  · contradiction

private theorem toSteps {base : Addr} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) : StepsN (program base) events.length s t := by
  induction run with
  | done => exact .refl _
  | next one rest ih =>
    cases one with
    | exec running fetched leaf grant => exact .step (.exec running fetched) ih

private theorem steps_deterministic (base : Addr) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have noHooks (pc : Addr) : (program base).externAt? pc = none := rfl
      have unique {a b c : State} (left : Step (program base) a b)
          (right : Step (program base) a c) : b = c := by
        cases left <;> cases right <;> simp_all [noHooks]
      have same := unique one other
      subst same
      exact ih tail

private theorem trace_length (base : Addr) (s : State) (q : Reservation) :
    (callTrace base s q).length = (path q).length  := List.length_map _

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s q entry
    obtain ⟨f, run, result, _, _, _, _, mem, _, _⟩ := executes base s q entry
    exact ⟨f, run, result, mem⟩
  · intro base s q entry
    obtain ⟨f, run, _, pc, sp, live, _, _, _, regs⟩ := executes base s q entry
    exact ⟨f, run, pc, sp, live, regs⟩
  · intro base s q entry
    obtain ⟨f, run, _, _, _, _, _, mem, _, _⟩ := executes base s q entry
    refine ⟨f, run, accesses base s q entry.layout, fun address outside => ?_⟩
    rw [mem]
    by_cases fits : q.enough
    · simp only [referenceMemory, reference, fits, if_true, applyChange]
      rw [write64_outside _ _ _ _ (fun i hit => outside ⟨fits, .inr (.inr (.inr (.inr ⟨i, hit⟩)))⟩),
        write64_outside _ _ _ _ (fun i hit => outside ⟨fits, .inr (.inr (.inr (.inl ⟨i, hit⟩)))⟩),
        write64_outside _ (stateAddr s q.offset) _ _ (fun i hit => outside ⟨fits, .inr (.inr (.inl ⟨i, hit⟩))⟩),
        write64_outside _ _ _ _ (fun i hit => outside ⟨fits, .inr (.inl ⟨i, hit⟩)⟩),
        write64_outside _ _ _ _ (fun i hit => outside ⟨fits, .inl ⟨i, hit⟩⟩)]
    · simp [referenceMemory, reference, fits]
  · intro base s q entry
    obtain ⟨f, run, _, target, _⟩ := executes base s q entry
    have actual : StepsN (program base) (path q).length s f := trace_length base s q ▸ toSteps run
    refine ⟨f, run, actual, target, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp member
    exact (entry.returnOutside ⟨i, path_bound q onPath⟩).symm
  · intro base s q entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s q) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp observed
      intro hit
      have fit := path_bound q onPath
      let byte : Fin (4 * words.length) := ⟨4 * i + j.val, by change 4 * i + j.val < 84; omega⟩
      apply (peers w member).2
      exact .inl ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s q)
        (direction : Bool) (p : Addr) (n : Nat) (present : event.2 = some (direction, p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      have access := accesses base s q entry.layout event observed direction p n present i
      apply (peers w member).2
      cases direction
      · rcases access with state | arg
        · exact .inr (.inl (hit ▸ state))
        · exact .inr (.inr (.inl (hit ▸ arg)))
      · rcases access with ⟨fits, count | last | size | kind | output⟩
        · exact .inr (.inl (hit ▸ wordInState s q 16 (by have fit := entry.layout.1.2.1; unfold QRoom.headerBytes at fit; omega) count))
        · exact .inr (.inl (hit ▸ wordInState s q q.last (q.bounds entry.layout fits).2.2.2.2.2.1 last))
        · exact .inr (.inl (hit ▸ wordInState s q q.offset (q.bounds entry.layout fits).2.2.2.2.2.2.1 size))
        · exact .inr (.inl (hit ▸ wordInState s q (q.offset + 8) (by have := (q.bounds entry.layout fits).2.2.2.2.2.2.2; omega) kind))
        · exact .inr (.inr (.inr (hit ▸ output)))
    obtain ⟨f, run, result, _, _, _, _, mem, _, _⟩ := executes base s q entry
    exact ⟨f, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t q r es et state arg out size count request
    obtain ⟨sf, sr, _⟩ := executes base s q es
    obtain ⟨tf, tr, _⟩ := executes base t r et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have pathEq : path q = path r := by simp [path, Reservation.enough, size, count, request]
    have offset : q.offset = r.offset := by simp [Reservation.offset, count]
    have last : q.last = r.last := by simp [Reservation.last, offset, request]
    simp only [callTrace, pathEq]
    congr 1
    funext i
    simp [eventAt, stateAddr, appendAddress, state, arg, out, offset, last]
  · intro base s q entry
    obtain ⟨f, run, zero, _, _, _, _, mem, frame, _⟩ := executes base s q entry
    exact ⟨f, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s q entry
    obtain ⟨f, run, _⟩ := executes base s q entry
    refine ⟨f, run, trace_length base s q ▸ toSteps run, ?_⟩
    rw [trace_length]
    by_cases fits : q.enough <;> simp [path, fits]
  · intro base s q entry
    obtain ⟨f, run, _, _, _, _, trace, _, frame, _⟩ := executes base s q entry
    exact ⟨f, run, trace, frame⟩

#print axioms equal

end Libp2p.QEvent.ARM64
