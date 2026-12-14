import Requirements.HashARM64Equal
import Proofs.HashARM64
import Proofs.HashARM64Concurrency

namespace Libp2p.Hash.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites StepsN write64_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem loopLength (n i : Nat) : (loopSites i n).length = 4 + 6 * n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [loopSites, ih]; omega

private theorem loopFacts (n i : Nat) (site : Nat × Nat)
    (member : site ∈ loopSites i n) :
    site.1 < 16 ∧ (site.1 = 8 → site.2 < i + n) := by
  obtain ⟨pc, index⟩ := site
  induction n generalizing i with
  | zero => simp [loopSites] at member; omega
  | succ n ih =>
    rcases List.mem_append.mp member with first | rest
    · simp at first
      omega
    · obtain ⟨pcFit, indexFit⟩ := ih (i + 1) rest
      exact ⟨pcFit, fun isLoad => by have := indexFit isLoad; omega⟩

private theorem onTrace (b : List UInt8) (site : Nat × Nat)
    (member : site ∈ [0, 1, 2, 3, 4, 5, 6].map (·, 0) ++ loopSites 0 b.length) :
    site.1 < 16 ∧ (site.1 = 8 → site.2 < b.length) := by
  rcases List.mem_append.mp member with first | rest
  · obtain ⟨pc, listed, rfl⟩ := List.mem_map.mp first
    simp at listed ⊢
    omega
  · simpa only [Nat.zero_add] using loopFacts b.length 0 site rest

private theorem accesses (base : Addr) (s : State) (b : List UInt8) (event : Access)
    (member : event ∈ callTrace base s b) (direction : Bool) (p : Addr) (width : Nat)
    (present : event.2 = some (direction, p, width)) (j : Fin width) :
    if direction then WriteAllowed s (atByte p j.val) else ReadAllowed s b (atByte p j.val) := by
  obtain ⟨site, membership, rfl⟩ := List.mem_map.mp member
  have facts := onTrace b site membership
  dsimp only [eventAt] at present
  split at present
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr ⟨j, rfl⟩
  · rename_i shape
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have bound := facts.2 shape
    have idx : j.val = 0 := by omega
    exact .inl ⟨⟨site.2, bound⟩, by simp [idx, atByte]⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact ⟨j, rfl⟩
  · contradiction

private theorem frame_memory (s : State) (b : List UInt8) (a : Addr)
    (apart : ¬ WriteAllowed s a) : (referenceMemory s b).cells a = s.mem.cells a :=
  write64_outside s.mem (s.readReg64 x2) a _ (fun i hit => apart ⟨i, hit⟩)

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
    obtain ⟨final, run, doneState⟩ := execute base s b entry
    exact ⟨final, run, doneState.status, doneState.mem⟩
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := execute base s b entry
    have status := congrArg State.status doneState.kept.ambient
    exact ⟨final, run, doneState.returned, doneState.kept.sp, status, doneState.kept.gpr⟩
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := execute base s b entry
    refine ⟨final, run, doneState.mem, accesses base s b, ?_⟩
    intro a apart
    rw [doneState.mem]
    exact frame_memory s b a apart
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := execute base s b entry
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
      let byte : Fin (4 * words.length) := ⟨4 * site.1 + j.val, by change 4 * site.1 + j.val < 64; omega⟩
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
    obtain ⟨final, run, doneState⟩ := execute base s b entry
    exact ⟨final, run, doneState.mem, doneState.status, retires_schedule run slots size code data⟩
  · intro base s t b c es et pointers lengths
    obtain ⟨sf, sr, _⟩ := execute base s b es
    obtain ⟨tf, tr, _⟩ := execute base t c et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have eq : eventAt base s = eventAt base t := by
      funext site
      unfold eventAt
      split <;> simp [pointers _ (by simp : Reg.x0 ∈ [Reg.x0, x1, x2]),
        pointers _ (by simp : x1 ∈ [Reg.x0, x1, x2]),
        pointers _ (by simp : x2 ∈ [Reg.x0, x1, x2])]
    simp [callTrace, lengths, eq]
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := execute base s b entry
    exact ⟨final, run, doneState.mem, doneState.status, doneState.kept.ambient⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s b entry
    obtain ⟨final, run, _⟩ := execute base s b entry
    refine ⟨final, run, toSteps run, ?_⟩
    simp [callTrace, loopLength]
    omega
  · intro base s b entry
    obtain ⟨final, run, doneState⟩ := execute base s b entry
    have trace := congrArg State.trace doneState.kept.ambient
    exact ⟨final, run, trace, doneState.kept.ambient⟩

end Libp2p.Hash.ARM64
