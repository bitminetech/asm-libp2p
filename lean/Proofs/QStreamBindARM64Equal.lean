import Requirements.QStreamBindARM64Equal
import Proofs.QStreamBindARM64
import Proofs.QStreamBindARM64Concurrency

namespace Libp2p.QStreamBind.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites StepsN write64_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem path_bound (b : Binding) {i : Nat} (member : i ∈ path b) : i < 19 := by
  by_cases within : b.key < b.geometry.count <;>
    simp [path, Binding.writesMap, within, List.mem_range'] at member <;> omega

private theorem map_site (b : Binding) (member : 16 ∈ path b) : b.key < b.geometry.count := by
  by_cases within : b.key < b.geometry.count
  · exact within
  ·
    simp [path, Binding.writesMap, within] at member

private theorem state_byte (s : State) (b : Binding) (offset n : Nat)
    (fits : offset + n ≤ b.extent) (i : Fin n) :
    InState s b (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem input_byte (s : State) (offset n : Nat)
    (fits : offset + n ≤ bindingBytes) (i : Fin n) :
    InInput s (inputAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [inputAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses (base : Addr) (s : State) (b : Binding) (event : Access)
    (member : event ∈ callTrace base s b) (direction : Bool) (p : Addr) (width : Nat)
    (present : event.2 = some (direction, p, width)) (i : Fin width) :
    InState s b (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, onPath, rfl⟩ := List.mem_map.mp member
  have header : 2008 ≤ b.geometry.start := b.layout.streams.startAfterHeader
  have table : b.geometry.start + b.geometry.count * 368 ≤ b.extent := b.layout.streams.inState
  have handle := (handle_fits b.layout b.inTable).1
  have map := b.layout.mapFits
  dsimp only [eventAt] at present
  split at present
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr (input_byte s handleField 8 (by decide) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inr (input_byte s slotField 8 (by decide) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s b _ 8 (by omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s b stateCountField 8 (by unfold stateCountField; omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s b stateStartField 8 (by unfold stateStartField StreamAt.streamOffsetField; omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    exact .inl (state_byte s b mapField 8 (by unfold mapField; omega) i)
  · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj present)
    have within : b.key < b.geometry.count := by
      apply map_site
      assumption
    exact .inl (state_byte s b _ 4 (map_fits b.layout within).1 i)
  · contradiction

private theorem frame_memory (s : State) (b : Binding) (a : Addr)
    (apart : ¬ WriteAllowed s b a) : (referenceMemory s b).cells a = s.mem.cells a := by
  have first := write64_outside s.mem (handleAddr s b) a b.handle
    (fun i hit => apart (.inl ⟨i, hit⟩))
  by_cases within : b.key < b.geometry.count
  · simp only [referenceMemory, mapUpdate, show handleSlot b.handle < b.geometry.count from within, if_true]
    exact (write32_outside _ (mapAddr s b) a _ (fun i hit => apart (.inr ⟨within, i, hit⟩))).trans first
  · simpa only [referenceMemory, mapUpdate, show ¬ handleSlot b.handle < b.geometry.count from within, if_false]
      using first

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

private theorem trace_length (base : Addr) (s : State) (b : Binding) :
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
    exact (entry.returnOutside ⟨i, path_bound b onPath⟩).symm
  · intro base s b entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s b) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp observed
      intro hit
      have fit := path_bound b onPath
      let byte : Fin (4 * words.length) := ⟨4 * i + j.val, by change 4 * i + j.val < 76; omega⟩
      apply (peers w member).2
      exact .inl ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s b)
        (direction : Bool) (p : Addr) (n : Nat) (present : event.2 = some (direction, p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      exact (peers w member).2 (.inr (hit ▸ accesses base s b event observed direction p n present i))
    obtain ⟨final, run, result, _, _, _, _, mem, _, _⟩ := executes base s b entry
    exact ⟨final, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t b c es et state arg count start map index key
    obtain ⟨sf, sr, _⟩ := executes base s b es
    obtain ⟨tf, tr, _⟩ := executes base t c et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have pathEq : path b = path c := by simp [path, Binding.writesMap, count, key]
    have off : handleOffset b.geometry b.index = handleOffset c.geometry c.index := by
      simp [handleOffset, start, index]
    have mapOff : mapOffset b.map b.handle = mapOffset c.map c.handle := by
      change b.map + b.key * mapStride = c.map + c.key * mapStride
      rw [map, key]
    simp [callTrace, pathEq, eventAt, inputAddr, stateAddr, handleAddr, mapAddr, state, arg, off, mapOff]
  · intro base s b entry
    obtain ⟨final, run, zero, _, _, _, _, mem, frame, _⟩ := executes base s b entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s b entry
    obtain ⟨final, run, _⟩ := executes base s b entry
    refine ⟨final, run, trace_length base s b ▸ toSteps run, ?_⟩
    rw [trace_length]
    cases writes : b.writesMap <;> simp [path, writes]
  · intro base s b entry
    obtain ⟨final, run, _, _, _, _, trace, _, frame, _⟩ := executes base s b entry
    exact ⟨final, run, trace, frame⟩

end Libp2p.QStreamBind.ARM64
