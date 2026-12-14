import Requirements.MuxRstARM64Equal
import Proofs.MuxRstARM64
import Proofs.MuxRstARM64Concurrency

namespace Libp2p.MuxRst.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites StepsN write64_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem path_bound (count : Word) {i : Nat} (member : i ∈ path count) : i < 10 := by
  cases room : hasRoom count <;> simp [path, room] at member <;> omega

private theorem slot_site (count : Word) (member : 5 ∈ path count) : hasRoom count = true := by
  cases room : hasRoom count <;> simp [path, room] at member ⊢

private theorem state_byte (s : State) (offset n : Nat)
    (fits : offset + n ≤ queueBytes) (i : Fin n) :
    InState s (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem input_byte (s : State) (offset n : Nat)
    (fits : offset + n ≤ inputBytes) (i : Fin n) :
    InInput s (inputAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [inputAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses (base : Addr) (s : State) (count : Word) (event : Access)
    (member : event ∈ callTrace base s count) (direction : Bool) (p : Addr) (width : Nat)
    (present : event.2 = some (direction, p, width)) (i : Fin width) :
    InState s (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, onPath, rfl⟩ := List.mem_map.mp member
  dsimp only [eventAt] at present
  split at present
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s 0 8 (by decide) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr (input_byte s 0 4 (by decide) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have room : hasRoom count = true := by apply slot_site; assumption
    exact .inl (state_byte s _ 4 (slot_fits room).2 i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s 0 8 (by decide) i)
  · contradiction

private theorem frame_memory (s : State) (count : Word) (reset : ResetWord) (a : Addr)
    (apart : ¬ WriteAllowed s count a) : (referenceMemory s count reset).cells a = s.mem.cells a := by
  by_cases room : hasRoom count = true
  · rw [referenceMemory, if_pos room]
    exact (write64_outside _ _ _ _ (fun i hit => apart ⟨room, .inl ⟨i, hit⟩⟩)).trans
      (write32_outside _ _ _ _ (fun i hit => apart ⟨room, .inr ⟨i, hit⟩⟩))
  · rw [referenceMemory, if_neg room]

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

private theorem trace_length (base : Addr) (s : State) (count : Word) :
    (callTrace base s count).length = (path count).length  := List.length_map _

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s count reset entry
    obtain ⟨final, run, result, _, _, _, _, mem, _, _⟩ := executes base s count reset entry
    exact ⟨final, run, result, mem⟩
  · intro base s count reset entry
    obtain ⟨final, run, _, pc, sp, live, _, _, _, regs⟩ := executes base s count reset entry
    exact ⟨final, run, pc, sp, live, regs⟩
  · intro base s count reset entry
    obtain ⟨final, run, _, _, _, _, _, mem, _, _⟩ := executes base s count reset entry
    refine ⟨final, run, mem, accesses base s count, ?_⟩
    intro a apart
    rw [mem]
    exact frame_memory s count reset a apart
  · intro base s count reset entry
    obtain ⟨final, run, _, target, _, _, _, _, _, _⟩ := executes base s count reset entry
    have actual : StepsN (program base) (path count).length s final := trace_length base s count ▸ toSteps run
    refine ⟨final, run, actual, target, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp member
    exact (entry.returnOutside ⟨i, path_bound count onPath⟩).symm
  · intro base s count reset entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s count) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp observed
      intro hit
      have fit := path_bound count onPath
      let byte : Fin (4 * words.length) := ⟨4 * i + j.val, by change 4 * i + j.val < 40; omega⟩
      apply (peers w member).2
      exact .inl ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s count)
        (direction : Bool) (p : Addr) (n : Nat) (present : event.2 = some (direction, p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      exact (peers w member).2 (.inr (hit ▸ accesses base s count event observed direction p n present i))
    obtain ⟨final, run, result, _, _, _, _, mem, _, _⟩ := executes base s count reset entry
    exact ⟨final, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t count reset other es et state arg
    obtain ⟨sf, sr, _⟩ := executes base s count reset es
    obtain ⟨tf, tr, _⟩ := executes base t count other et
    refine ⟨sf, tf, sr, tr, ?_⟩
    simp [callTrace, eventAt, inputAddr, stateAddr, slotAddr, state, arg]
  · intro base s count reset entry
    obtain ⟨final, run, zero, _, _, _, _, mem, frame, _⟩ := executes base s count reset entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s count reset entry
    obtain ⟨final, run, _⟩ := executes base s count reset entry
    refine ⟨final, run, trace_length base s count ▸ toSteps run, ?_⟩
    rw [trace_length]
    cases room : hasRoom count <;> simp [path, room]
  · intro base s count reset entry
    obtain ⟨final, run, _, _, _, _, trace, _, frame, _⟩ := executes base s count reset entry
    exact ⟨final, run, trace, frame⟩

end Libp2p.MuxRst.ARM64
