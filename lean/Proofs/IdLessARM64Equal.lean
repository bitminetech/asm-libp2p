import Requirements.IdLessARM64Equal
import Proofs.IdLessARM64
import Proofs.IdLessARM64Concurrency

namespace Libp2p.IdLess.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites StepsN write64_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem loopBounds (left right : List UInt8) (i : Nat) :
    (loopSites i left right).length ≤ 8 + 8 * min left.length right.length := by
  induction left generalizing right i with
  | nil => cases right <;> simp [loopSites, finishSites]
  | cons x xs ih =>
    cases right with
    | nil => simp [loopSites, finishSites]
    | cons y ys =>
      have rest := ih ys (i + 1)
      by_cases lt : x.toNat < y.toNat <;> by_cases gt : y.toNat < x.toNat <;>
        simp [loopSites, finishSites, lt, gt, Nat.add_min_add_right] <;> omega

private theorem loopFacts (left right : List UInt8) (i : Nat) (site : Nat × Nat)
    (member : site ∈ loopSites i left right) :
    site.1 < 21 ∧ ((site.1 = 6 ∨ site.1 = 7) → site.2 < i + min left.length right.length) := by
  obtain ⟨site, index⟩ := site
  induction left generalizing right i with
  | nil =>
    cases right <;> simp [loopSites, finishSites] at member <;> omega
  | cons x xs ih =>
    cases right with
    | nil => simp [loopSites, finishSites] at member; omega
    | cons y ys =>
      by_cases lt : x.toNat < y.toNat
      · simp [loopSites, finishSites, lt] at member
        simp only [List.length_cons, Nat.add_min_add_right]
        omega
      · by_cases gt : y.toNat < x.toNat
        · simp [loopSites, finishSites, lt, gt] at member
          simp only [List.length_cons, Nat.add_min_add_right]
          omega
        · simp only [loopSites, lt, gt, if_false, List.mem_append] at member
          simp only [List.length_cons, Nat.add_min_add_right]
          rcases member with first | rest
          · simp at first
            omega
          · obtain ⟨bounded, bytes⟩ := ih ys (i + 1) rest
            exact ⟨bounded, fun payload => by have n := bytes payload; omega⟩

private theorem onTrace (b : Input) (site : Nat × Nat)
    (member : site ∈ [0, 1, 2, 3, 4].map (·, 0) ++ loopSites 0 b.left b.right) :
    site.1 < 21 ∧ ((site.1 = 6 ∨ site.1 = 7) → site.2 < min b.left.length b.right.length) := by
  obtain ⟨n, index⟩ := site
  rcases List.mem_append.mp member with first | rest
  · simp at first
    omega
  · simpa only [Nat.zero_add] using loopFacts b.left b.right 0 (n, index) rest

private theorem accesses (base : Addr) (s : State) (b : Input) (event : Access)
    (member : event ∈ callTrace base s b) (direction : Bool) (p : Addr) (width : Nat)
    (present : event.2 = some (direction, p, width)) (j : Fin width) :
    if direction then WriteAllowed s (atByte p j.val) else ReadAllowed s b (atByte p j.val) := by
  obtain ⟨site, membership, rfl⟩ := List.mem_map.mp member
  have facts := onTrace b site membership
  dsimp only [eventAt] at present
  split at present
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr (.inr (.inl ⟨j, rfl⟩))
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr (.inr (.inr ⟨j, rfl⟩))
  · rename_i shape
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have bound := facts.2 (.inl shape)
    have idx : j.val = 0 := by omega
    have left : site.2 < b.left.length := Nat.lt_of_lt_of_le bound (Nat.min_le_left _ _)
    exact .inl ⟨⟨site.2, left⟩, by simp [idx, atByte]⟩
  · rename_i shape
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have bound := facts.2 (.inr shape)
    have idx : j.val = 0 := by omega
    have right : site.2 < b.right.length := Nat.lt_of_lt_of_le bound (Nat.min_le_right _ _)
    exact .inr (.inl ⟨⟨site.2, right⟩, by simp [idx, atByte]⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact ⟨j, rfl⟩
  · contradiction

private theorem frame_memory (s : State) (b : Input) (a : Addr)
    (apart : ¬ WriteAllowed s a) : (referenceMemory s b).cells a = s.mem.cells a :=
  write64_outside s.mem (s.readReg64 x4) a _ (fun i hit => apart ⟨i, hit⟩)

private theorem toSteps {base : Addr} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) : StepsN (program base) events.length s t := by
  induction run with
  | done => exact .refl _
  | next one rest ih =>
    cases one with
    | exec inst running fetched leaf grant => exact .step (.exec running fetched) ih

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

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := executes base s b entry
    exact ⟨final, run, doneState.status, doneState.mem⟩
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := executes base s b entry
    have status := congrArg State.status doneState.kept.ambient
    exact ⟨final, run, doneState.returned, doneState.kept.sp, status, doneState.kept.gpr⟩
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := executes base s b entry
    refine ⟨final, run, doneState.mem, accesses base s b, ?_⟩
    intro a apart
    rw [doneState.mem]
    exact frame_memory s b a apart
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := executes base s b entry
    have actual := toSteps run
    refine ⟨final, run, actual, doneState.returned, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨site, onPath, rfl⟩ := List.mem_map.mp member
    exact (entry.returnOutside ⟨site.1, (onTrace b site onPath).1⟩).symm
  · intro base s b entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s b) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨site, onPath, rfl⟩ := List.mem_map.mp observed
      intro hit
      have fit := (onTrace b site onPath).1
      let byte : Fin (4 * words.length) := ⟨4 * site.1 + j.val, by change 4 * site.1 + j.val < 84; omega⟩
      apply (peers w member).2
      exact .inl ⟨byte, by simpa [eventAt, atByte, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s b)
        (direction : Bool) (p : Addr) (n : Nat) (present : event.2 = some (direction, p, n)) (j : Fin n) :
        p + BitVec.ofNat 64 j.val ≠ w.1 := by
      intro hit
      have access := accesses base s b event observed direction p n present j
      cases direction with
      | false => exact (peers w member).2 (.inr (.inl (hit ▸ access)))
      | true => exact (peers w member).2 (.inr (.inr (hit ▸ access)))
    obtain ⟨final, run, doneState⟩ := executes base s b entry
    exact ⟨final, run, doneState.mem, doneState.status, retires_schedule run slots size code data⟩
  · intro base s t b c es et pointers left right
    obtain ⟨sf, sr, _⟩ := executes base s b es
    obtain ⟨tf, tr, _⟩ := executes base t c et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have eq : eventAt base s = eventAt base t := by
      funext site
      unfold eventAt
      split <;> simp [pointers _ (by simp : Reg.x0 ∈ [Reg.x0, x1, x2, x3, x4]),
        pointers _ (by simp : x1 ∈ [Reg.x0, x1, x2, x3, x4]),
        pointers _ (by simp : x2 ∈ [Reg.x0, x1, x2, x3, x4]),
        pointers _ (by simp : x3 ∈ [Reg.x0, x1, x2, x3, x4]),
        pointers _ (by simp : x4 ∈ [Reg.x0, x1, x2, x3, x4])]
    simp [callTrace, left, right, eq]
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := executes base s b entry
    exact ⟨final, run, doneState.mem, doneState.status, doneState.kept.ambient⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s b entry
    obtain ⟨final, run, _⟩ := executes base s b entry
    have length := loopBounds b.left b.right 0
    refine ⟨final, run, toSteps run, ?_⟩
    simp only [callTrace, List.length_map, List.length_append]
    change 5 + (loopSites 0 b.left b.right).length ≤ _
    omega
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := executes base s b entry
    have trace := congrArg State.trace doneState.kept.ambient
    exact ⟨final, run, trace, doneState.kept.ambient⟩

end Libp2p.IdLess.ARM64
