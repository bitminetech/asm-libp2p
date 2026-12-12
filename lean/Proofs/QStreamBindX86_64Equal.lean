import Requirements.QStreamBindX86_64Equal
import Proofs.QStreamBindX86_64
import Proofs.QStreamBindX86_64Concurrency

namespace Libp2p.QStreamBind.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq writeN_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem path_bound (b : Binding) {i : Nat} (member : i ∈ path b) : i < 14 := by
  by_cases within : b.key < b.geometry.count <;>
    simp [path, Binding.writesMap, within, List.mem_range'] at member <;> omega

private theorem map_site (b : Binding) (member : 11 ∈ path b) : b.key < b.geometry.count := by
  by_cases within : b.key < b.geometry.count
  · exact within
  ·
    simp [path, Binding.writesMap, within] at member

private theorem state_byte (s : Cpu) (b : Binding) (offset n : Nat)
    (fits : offset + n ≤ b.extent) (i : Fin n) :
    InState s b (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem input_byte (s : Cpu) (offset n : Nat)
    (fits : offset + n ≤ bindingBytes) (i : Fin n) :
    InInput s (inputAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [inputAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses (base : Addr) (s : Cpu) (b : Binding) (event : Event)
    (member : event ∈ callTrace base s b) (direction : Bool) (p : Addr) (width : Nat)
    (present : (direction, p, width) ∈ event.2) (i : Fin width) :
    InState s b (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨
      InStack s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, onPath, rfl⟩ := List.mem_map.mp member
  have header : 2008 ≤ b.geometry.start := b.layout.streams.startAfterHeader
  have table : b.geometry.start + b.geometry.count * 368 ≤ b.extent := b.layout.streams.inState
  have handle := (handle_fits b.layout b.inTable).1
  have map := b.layout.mapFits
  dsimp only [eventAt] at present
  split at present
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at present
  all_goals obtain ⟨_, rfl, rfl⟩ := present
  · exact .inr (.inl (input_byte s handleField 8 (by decide) i))
  · exact .inr (.inl (input_byte s slotField 8 (by decide) i))
  · exact .inl (state_byte s b _ 8 (by omega) i)
  · exact .inl (state_byte s b stateCountField 8 (by unfold stateCountField; omega) i)
  · exact .inl (state_byte s b stateStartField 8 (by unfold stateStartField StreamAt.streamOffsetField; omega) i)
  · exact .inl (state_byte s b mapField 8 (by unfold mapField; omega) i)
  · have within : b.key < b.geometry.count := by
      apply map_site
      assumption
    exact .inl (state_byte s b _ 4 (map_fits b.layout within).1 i)
  · exact .inr (.inr ⟨i, rfl⟩)

private theorem frame_memory (s : Cpu) (b : Binding) (a : Addr)
    (apart : ¬ WriteAllowed s b a) : (referenceMemory s b).read a = s.mem.read a := by
  have first := writeN_outside s.mem (handleAddr s b) a b.handle 8
    (fun i bound hit => apart (.inl ⟨⟨i, bound⟩, hit⟩))
  by_cases within : b.key < b.geometry.count
  · simp only [referenceMemory, mapUpdate, show handleSlot b.handle < b.geometry.count from within, if_true]
    exact (writeN_outside _ (mapAddr s b) a _ 4 (fun i bound hit => apart (.inr ⟨within, ⟨i, bound⟩, hit⟩))).trans first
  · simpa only [referenceMemory, mapUpdate, show ¬ handleSlot b.handle < b.geometry.count from within, if_false]
      using first

private theorem toRuns {base : Addr} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) : Runs base events.length s t := by
  induction run with
  | done => exact .refl _
  | next one rest ih =>
    cases one with
    | exec i running fetched => exact .step running fetched ih

private theorem steps_deterministic (base : Addr) {n : Nat} {s left right : Cpu}
    (a : Runs base n s left) (b : Runs base n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step running fetched tail ih =>
    cases b with
    | step _ other rest =>
      rw [fetched] at other
      cases other
      exact ih rest

private theorem trace_length (base : Addr) (s : Cpu) (b : Binding) :
    (callTrace base s b).length = (path b).length  := List.length_map _

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s b entry
    obtain ⟨final, run, result, _, _, _, mem, _, _, _⟩ := executes base s b entry
    exact ⟨final, run, result, mem⟩
  · intro base s b entry
    obtain ⟨final, run, _, pc, sp, live, _, _, _, regs⟩ := executes base s b entry
    exact ⟨final, run, pc, sp, live, regs⟩
  · intro base s b entry
    obtain ⟨final, run, _, _, _, _, mem, _, _, _⟩ := executes base s b entry
    refine ⟨final, run, mem, accesses base s b, ?_⟩
    intro a apart
    rw [mem]
    exact frame_memory s b a apart
  · intro base s b entry
    obtain ⟨final, run, _, target, _, _, _, _, _, _⟩ := executes base s b entry
    have actual : Runs base (path b).length s final := trace_length base s b ▸ toRuns run
    refine ⟨final, run, actual, target, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp member
    have fits : i < offsets.length := path_bound b onPath
    have member := List.getElem_mem (l := offsets) fits
    simpa only [eventAt, getElem!_pos offsets i fits] using (entry.returnOutside offsets[i] member).symm
  · intro base s b entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < image.length) :
        base + BitVec.ofNat 64 i ≠ w.1 := by
      intro hit
      exact (peers w member).2 (.inl ⟨⟨i, inside⟩, hit.symm⟩)
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s b)
        (direction : Bool) (p : Addr) (n : Nat) (present : (direction, p, n) ∈ event.2)
        (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
      intro hit
      exact (peers w member).2 (.inr (hit ▸ accesses base s b event observed direction p n present ⟨i, inside⟩))
    obtain ⟨final, run, result, _, _, _, mem, _, _, _⟩ := executes base s b entry
    exact ⟨final, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t b c es et state arg stack count start map index key
    obtain ⟨sf, sr, _⟩ := executes base s b es
    obtain ⟨tf, tr, _⟩ := executes base t c et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have pathEq : path b = path c := by simp [path, Binding.writesMap, count, key]
    have off : handleOffset b.geometry b.index = handleOffset c.geometry c.index := by
      simp [handleOffset, start, index]
    have mapOff : mapOffset b.map b.handle = mapOffset c.map c.handle := by
      change b.map + b.key * mapStride = c.map + c.key * mapStride
      rw [map, key]
    simp [callTrace, pathEq, eventAt, inputAddr, stateAddr, handleAddr, mapAddr, state, arg, stack, off, mapOff]
  · intro base s b entry
    obtain ⟨final, run, zero, _, _, _, mem, frame, _, _⟩ := executes base s b entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s b entry
    obtain ⟨final, run, _⟩ := executes base s b entry
    refine ⟨final, run, trace_length base s b ▸ toRuns run, ?_⟩
    rw [trace_length]
    cases writes : b.writesMap <;> simp [path, writes]
  · intro base s b entry
    obtain ⟨final, run, _, _, _, live, _, frame, oracle, _⟩ := executes base s b entry
    exact ⟨final, run, live, oracle, frame⟩

end Libp2p.QStreamBind.X86_64
