import Requirements.MuxRstX86_64Equal
import Proofs.MuxRstX86_64
import Proofs.MuxRstX86_64Concurrency

namespace Libp2p.MuxRst.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq writeN_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem path_bound (count : Word) {i : Nat} (member : i ∈ path count) : i < 9 := by
  cases room : hasRoom count <;> simp [path, room] at member <;> omega

private theorem slot_site (count : Word) (member : 4 ∈ path count) : hasRoom count = true := by
  cases room : hasRoom count <;> simp [path, room] at member ⊢

private theorem state_byte (s : Cpu) (offset n : Nat)
    (fits : offset + n ≤ queueBytes) (i : Fin n) :
    InState s (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem input_byte (s : Cpu) (offset n : Nat)
    (fits : offset + n ≤ inputBytes) (i : Fin n) :
    InInput s (inputAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [inputAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses (base : Addr) (s : Cpu) (count : Word) (event : Event)
    (member : event ∈ callTrace base s count) (direction : Bool) (p : Addr) (width : Nat)
    (present : (direction, p, width) ∈ event.2) (i : Fin width) :
    InState s (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨
      InStack s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, onPath, rfl⟩ := List.mem_map.mp member
  dsimp only [eventAt] at present
  split at present
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at present
  all_goals obtain ⟨_, rfl, rfl⟩ := present
  · exact .inl (state_byte s 0 8 (by decide) i)
  · exact .inr (.inl (input_byte s 0 4 (by decide) i))
  · have room : hasRoom count = true := by apply slot_site; assumption
    exact .inl (state_byte s _ 4 (slot_fits room).2 i)
  · exact .inl (state_byte s 0 8 (by decide) i)
  · exact .inr (.inr ⟨i, rfl⟩)

private theorem frame_memory (s : Cpu) (count : Word) (reset : ResetWord) (a : Addr)
    (apart : ¬ WriteAllowed s count a) : (referenceMemory s count reset).read a = s.mem.read a := by
  by_cases room : hasRoom count = true
  · rw [referenceMemory, if_pos room]
    exact (writeN_outside _ _ _ _ 8 (fun i bound hit => apart ⟨room, .inl ⟨⟨i, bound⟩, hit⟩⟩)).trans
      (writeN_outside _ _ _ _ 4 (fun i bound hit => apart ⟨room, .inr ⟨⟨i, bound⟩, hit⟩⟩))
  · rw [referenceMemory, if_neg room]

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

private theorem trace_length (base : Addr) (s : Cpu) (count : Word) :
    (callTrace base s count).length = (path count).length  := List.length_map _

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s count reset entry
    obtain ⟨final, run, result, _, _, _, mem, _, _, _⟩ := executes base s count reset entry
    exact ⟨final, run, result, mem⟩
  · intro base s count reset entry
    obtain ⟨final, run, _, pc, sp, live, _, _, _, regs⟩ := executes base s count reset entry
    exact ⟨final, run, pc, sp, live, regs⟩
  · intro base s count reset entry
    obtain ⟨final, run, _, _, _, _, mem, _, _, _⟩ := executes base s count reset entry
    refine ⟨final, run, mem, accesses base s count, ?_⟩
    intro a apart
    rw [mem]
    exact frame_memory s count reset a apart
  · intro base s count reset entry
    obtain ⟨final, run, _, target, _, _, _, _, _, _⟩ := executes base s count reset entry
    have actual : Runs base (path count).length s final := trace_length base s count ▸ toRuns run
    refine ⟨final, run, actual, target, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp member
    have fits : i < offsets.length := path_bound count onPath
    have member := List.getElem_mem (l := offsets) fits
    simpa only [eventAt, getElem!_pos offsets i fits] using (entry.returnOutside offsets[i] member).symm
  · intro base s count reset entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < image.length) :
        base + BitVec.ofNat 64 i ≠ w.1 := by
      intro hit
      exact (peers w member).2 (.inl ⟨⟨i, inside⟩, hit.symm⟩)
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s count)
        (direction : Bool) (p : Addr) (n : Nat) (present : (direction, p, n) ∈ event.2)
        (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
      intro hit
      exact (peers w member).2 (.inr (hit ▸ accesses base s count event observed direction p n present ⟨i, inside⟩))
    obtain ⟨final, run, result, _, _, _, mem, _, _, _⟩ := executes base s count reset entry
    exact ⟨final, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t count reset other es et state arg stack
    obtain ⟨sf, sr, _⟩ := executes base s count reset es
    obtain ⟨tf, tr, _⟩ := executes base t count other et
    refine ⟨sf, tf, sr, tr, ?_⟩
    simp [callTrace, eventAt, inputAddr, stateAddr, slotAddr, state, arg, stack]
  · intro base s count reset entry
    obtain ⟨final, run, zero, _, _, _, mem, frame, _, _⟩ := executes base s count reset entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s count reset entry
    obtain ⟨final, run, _⟩ := executes base s count reset entry
    refine ⟨final, run, trace_length base s count ▸ toRuns run, ?_⟩
    rw [trace_length]
    cases room : hasRoom count <;> simp [path, room]
  · intro base s count reset entry
    obtain ⟨final, run, _, _, _, live, _, frame, oracle, _⟩ := executes base s count reset entry
    exact ⟨final, run, live, oracle, frame⟩

end Libp2p.MuxRst.X86_64
