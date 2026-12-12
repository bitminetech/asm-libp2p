import Requirements.QStreamOfX86_64Equal
import Proofs.QStreamOfX86_64
import Proofs.QStreamOfX86_64Concurrency

namespace Libp2p.QStreamOf.X86_64
open X86
open QStreamBind (stateStartField stateCountField mapField)
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq writeN_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem pathFacts (b : Lookup) {i : Nat} (member : i ∈ path b) :
    i < 20 ∧ (i = 7 → b.key < b.geometry.count) ∧
      ((i = 12 ∨ i = 14) → b.index.toNat < b.geometry.count) := by
  by_cases km : b.key < b.geometry.count <;> by_cases ir : b.index.toNat < b.geometry.count <;>
    by_cases ac : b.live = 0#32 <;> by_cases mt : b.id = b.handle <;>
    simp [path, km, ir, ac, mt, List.mem_append] at member <;> simp_all <;> omega

private theorem state_byte (s : Cpu) (b : Lookup) (offset n : Nat)
    (fits : offset + n ≤ b.extent) (i : Fin n) :
    InState s b (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses (base : Addr) (s : Cpu) (b : Lookup) (event : Event)
    (member : event ∈ callTrace base s b) (direction : Bool) (p : Addr) (width : Nat)
    (present : (direction, p, width) ∈ event.2) (i : Fin width) :
    InState s b (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨
      InStack s (p + BitVec.ofNat 64 i.val) ∨ WriteAllowed s b (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, onPath, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, mapGate, rowGate⟩ := pathFacts b onPath
  have header : 2008 ≤ b.geometry.start := b.layout.streams.startAfterHeader
  have table : b.geometry.start + b.geometry.count * 368 ≤ b.extent := b.layout.streams.inState
  dsimp only [eventAt] at present
  split at present
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at present
  all_goals obtain ⟨_, rfl, rfl⟩ := present
  · exact .inr (.inl ⟨i.val, i.isLt, rfl⟩)
  · exact .inl (state_byte s b stateCountField 8 (by unfold stateCountField; omega) i)
  · exact .inl (state_byte s b mapField 8 (by unfold mapField; omega) i)
  · exact .inl (state_byte s b _ 4 (b.map_fits (mapGate rfl)).1 i)
  · exact .inl (state_byte s b stateStartField 8 (by unfold stateStartField Libp2p.StreamAt.streamOffsetField; omega) i)
  · have fit := (b.record_fits (rowGate (.inl rfl))).2.1
    exact .inl (state_byte s b _ 4 (by unfold liveField; omega) i)
  · have fit := (b.record_fits (rowGate (.inr rfl))).2.1
    exact .inl (state_byte s b _ 8 (by unfold idField; omega) i)
  · exact .inr (.inr (.inr ⟨i, rfl⟩))
  · exact .inr (.inr (.inl ⟨i, rfl⟩))

private theorem frame_memory (s : Cpu) (b : Lookup) (a : Addr)
    (apart : ¬ WriteAllowed s b a) : (referenceMemory s b).read a = s.mem.read a :=
  writeN_outside s.mem (outputAddr s) a _ 8 (fun i fit hit => apart ⟨⟨i, fit⟩, hit⟩)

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

private theorem trace_length (base : Addr) (s : Cpu) (b : Lookup) :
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
    have fits : i < offsets.length := (pathFacts b onPath).1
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
  · intro base s t b c es et state arg stack dest start count map handle index live id
    obtain ⟨sf, sr, _⟩ := executes base s b es
    obtain ⟨tf, tr, _⟩ := executes base t c et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have key : b.key = c.key := congrArg QStreamBind.handleSlot handle
    have pathEq : path b = path c := by simp [path, key, count, index, live, id, handle]
    have slot : b.slot = c.slot := by simp [Lookup.slot, start, index]
    have mapWord : b.mapWord = c.mapWord := by simp [Lookup.mapWord, map, handle]
    simp only [callTrace, pathEq]
    congr 1
    funext i
    simp [eventAt, inputAddr, stateAddr, outputAddr, arg, state, stack, dest, slot, mapWord]
  · intro base s b entry
    obtain ⟨final, run, zero, _, _, _, mem, frame, _, _⟩ := executes base s b entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s b entry
    obtain ⟨final, run, _⟩ := executes base s b entry
    refine ⟨final, run, trace_length base s b ▸ toRuns run, ?_⟩
    rw [trace_length]
    by_cases km : b.key < b.geometry.count <;> by_cases ir : b.index.toNat < b.geometry.count <;>
      by_cases ac : b.live = 0#32 <;> by_cases mt : b.id = b.handle <;>
      simp [path, km, ir, ac, mt]
  · intro base s b entry
    obtain ⟨final, run, _, _, _, live, _, frame, oracle, _⟩ := executes base s b entry
    exact ⟨final, run, live, oracle, frame⟩

end Libp2p.QStreamOf.X86_64
