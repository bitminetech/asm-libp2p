import Requirements.QConnOfARM64Equal
import Proofs.QConnOfARM64
import Proofs.QConnOfARM64Concurrency

namespace Libp2p.QConnOf.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites StepsN write64_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem pathFacts (b : Lookup) {i : Nat} (member : i ∈ path b) :
    i < 26 ∧ (i = 7 → b.inMap) ∧ ((i = 14 ∨ i = 16 ∨ i = 19) → b.inRows) := by
  by_cases km : b.inMap <;> by_cases ir : b.inRows <;> by_cases ac : b.active <;>
    by_cases qu : b.quic <;> by_cases mt : b.matches <;>
    simp [path, Lookup.path, Lookup.stage, km, ir, ac, qu, mt, List.mem_range] at member <;>
    simp_all <;> omega

private theorem state_byte (s : State) (b : Lookup) (offset n : Nat)
    (fits : offset + n ≤ b.extent) (i : Fin n) :
    InState s b (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses (base : Addr) (s : State) (b : Lookup) (event : Access)
    (member : event ∈ callTrace base s b) (direction : Bool) (p : Addr) (width : Nat)
    (present : event.2 = some (direction, p, width)) (i : Fin width) :
    InState s b (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨
      WriteAllowed s b (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, onPath, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, mapGate, rowGate⟩ := pathFacts b onPath
  have header := b.layout.connections.startAfterHeader
  have table := b.layout.connections.inState
  dsimp only [eventAt] at present
  split at present
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr (.inl ⟨i.val, i.isLt, rfl⟩)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s b Conn.stateCountField 8 (by unfold Conn.stateCountField; omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s b QConnBind.mapField 8 (by unfold QConnBind.mapField; omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s b _ 4 (b.map_fits (mapGate rfl)) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s b Conn.stateStartField 8 (by unfold Conn.stateStartField; omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have fit := b.row_fits (rowGate (.inl rfl))
    exact .inl (state_byte s b _ 4 (by unfold phaseField Conn.stride at *; omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have fit := b.row_fits (rowGate (.inr (.inl rfl)))
    exact .inl (state_byte s b _ 8 (by unfold flagsField Conn.stride at *; omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have fit := b.row_fits (rowGate (.inr (.inr rfl)))
    exact .inl (state_byte s b _ 8 (by unfold QConnBind.handleInSlot Conn.stride at *; omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr (.inr ⟨i, rfl⟩)
  · contradiction

private theorem frame_memory (s : State) (b : Lookup) (a : Addr)
    (apart : ¬ WriteAllowed s b a) : (referenceMemory s b).cells a = s.mem.cells a :=
  write64_outside s.mem (resultAddr s) a _ (fun i hit => apart ⟨i, hit⟩)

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

private theorem trace_length (base : Addr) (s : State) (b : Lookup) :
    (callTrace base s b).length = (path b).length  := List.length_map _

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s b entry
    obtain ⟨final, run, result, _, _, _, _, mem, _, _⟩ := executes base s b entry
    exact ⟨final, run, result, mem⟩
  · intro base s b entry
    obtain ⟨final, run, _, pc, sp, live, _, _, _, regs⟩ := executes base s b entry
    exact ⟨final, run, pc, sp, live, regs⟩
  · intro base s b entry
    obtain ⟨final, run, _, _, _, _, _, mem, _, _⟩ := executes base s b entry
    refine ⟨final, run, mem, accesses base s b, ?_⟩
    intro a apart
    rw [mem]
    exact frame_memory s b a apart
  · intro base s b entry
    obtain ⟨final, run, _, target, _, _, _, _, _, _⟩ := executes base s b entry
    have actual : StepsN (program base) (path b).length s final := trace_length base s b ▸ toSteps run
    refine ⟨final, run, actual, target, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp member
    exact (entry.returnOutside ⟨i, (pathFacts b onPath).1⟩).symm
  · intro base s b entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s b) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp observed
      intro hit
      have fit := (pathFacts b onPath).1
      let byte : Fin (4 * words.length) := ⟨4 * i + j.val, by change 4 * i + j.val < 104; omega⟩
      apply (peers w member).2
      exact .inl ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s b)
        (direction : Bool) (p : Addr) (n : Nat) (present : event.2 = some (direction, p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      exact (peers w member).2 (.inr (hit ▸ accesses base s b event observed direction p n present i))
    obtain ⟨final, run, result, _, _, _, _, mem, _, _⟩ := executes base s b entry
    exact ⟨final, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t b c es et state arg dest stage offset mapOffset
    obtain ⟨sf, sr, _⟩ := executes base s b es
    obtain ⟨tf, tr, _⟩ := executes base t c et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have pathEq : path b = path c := by simp [path, Lookup.path, stage]
    have addrArg : inputAddr s = inputAddr t := arg
    simp [callTrace, pathEq, eventAt, addrArg, stateAddr, dest, state, offset, mapOffset]
  · intro base s b entry
    obtain ⟨final, run, zero, _, _, _, _, mem, frame, _⟩ := executes base s b entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s b entry
    obtain ⟨final, run, _⟩ := executes base s b entry
    refine ⟨final, run, trace_length base s b ▸ toSteps run, ?_⟩
    rw [trace_length]
    by_cases km : b.inMap <;> by_cases ir : b.inRows <;> by_cases ac : b.active <;>
      by_cases qu : b.quic <;> by_cases mt : b.matches <;>
      simp [path, Lookup.path, Lookup.stage, km, ir, ac, qu, mt] <;> decide
  · intro base s b entry
    obtain ⟨final, run, _, _, _, _, trace, _, frame, _⟩ := executes base s b entry
    exact ⟨final, run, trace, frame⟩

end Libp2p.QConnOf.ARM64
