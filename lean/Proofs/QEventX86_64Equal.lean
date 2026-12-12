import Requirements.QEventX86_64Equal
import Proofs.QEventX86_64
import Proofs.QEventX86_64Concurrency

namespace Libp2p.QEvent.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq writeN_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5000

private theorem path_bound (b : Reservation) {i : Nat} (member : i ∈ path b) : i < 20 := by
  by_cases fits : b.enough <;> simp [path, fits, List.mem_append, List.mem_map] at member <;> omega

private theorem state_byte (s : Cpu) (b : Reservation) (offset n : Nat)
    (fits : offset + n ≤ b.header.size.toNat) (i : Fin n) :
    InState s b (stateAddr s offset + BitVec.ofNat 64 i.val) := by
  refine ⟨offset + i.val, by omega, ?_⟩
  simp only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem writing_site (b : Reservation) {i : Nat} (member : i ∈ path b)
    (write : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) : b.enough := by
  by_cases h : b.enough
  · exact h
  · simp [path, h, List.mem_append] at member
    omega

private theorem accesses (base : Addr) (s : Cpu) (b : Reservation) (layout : b.Layout) (event : Event)
    (member : event ∈ callTrace base s b) (direction : Bool) (p : Addr) (width : Nat)
    (present : (direction, p, width) ∈ event.2) (i : Fin width) :
    InState s b (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨
      InStack s (p + BitVec.ofNat 64 i.val) ∨ (b.enough ∧ InWord (p + BitVec.ofNat 64 i.val) (outputAddr s)) := by
  obtain ⟨k, onPath, rfl⟩ := List.mem_map.mp member
  have header : 24 ≤ b.header.size.toNat := by have fit := layout.1.2.1; unfold QRoom.headerBytes at fit; omega
  dsimp only [eventAt] at present
  split at present
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at present
  all_goals obtain ⟨_, rfl, rfl⟩ := present
  · exact .inr (.inl (.inl ⟨i, rfl⟩))
  · exact .inr (.inl (.inr ⟨i, rfl⟩))
  · exact .inl (state_byte s b 0 8 (by omega) i)
  · exact .inl (state_byte s b 16 8 (by omega) i)
  · exact .inl (state_byte s b 16 8 (by omega) i)
  · have fits := writing_site b onPath (.inr (.inl rfl))
    exact .inl (state_byte s b b.last 8 (b.bounds layout fits).2.2.2.2.2.1 i)
  · have fits := writing_site b onPath (.inr (.inr (.inl rfl)))
    exact .inl (state_byte s b b.offset 8 (b.bounds layout fits).2.2.2.2.2.2.1 i)
  · have fits := writing_site b onPath (.inr (.inr (.inr (.inl rfl))))
    have limit := (b.bounds layout fits).2.2.2.2.2.2.2
    exact .inl (state_byte s b (b.offset + 8) 8 (by omega) i)
  · exact .inr (.inr (.inr ⟨writing_site b onPath (.inr (.inr (.inr (.inr rfl)))), ⟨i, rfl⟩⟩))
  · exact .inr (.inr (.inl ⟨i, rfl⟩))
  · exact .inr (.inr (.inl ⟨i, rfl⟩))

private theorem frame_memory (s : Cpu) (b : Reservation) (a : Addr)
    (apart : ¬ WriteAllowed s b a) : (referenceMemory s b).read a = s.mem.read a := by
  by_cases fits : b.enough
  · simp only [referenceMemory, reference, if_pos fits, applyChange, Mem.writeSize, Size.bytes]
    rw [writeN_outside _ _ _ _ 8 (fun i hi hit => apart ⟨fits, .inr (.inr (.inr (.inr ⟨⟨i, hi⟩, hit⟩)))⟩),
      writeN_outside _ _ _ _ 8 (fun i hi hit => apart ⟨fits, .inr (.inr (.inr (.inl ⟨⟨i, hi⟩, hit⟩)))⟩),
      writeN_outside _ (stateAddr s b.offset) _ _ 8 (fun i hi hit => apart ⟨fits, .inr (.inr (.inl ⟨⟨i, hi⟩, hit⟩))⟩),
      writeN_outside _ _ _ _ 8 (fun i hi hit => apart ⟨fits, .inr (.inl ⟨⟨i, hi⟩, hit⟩)⟩),
      writeN_outside _ _ _ _ 8 (fun i hi hit => apart ⟨fits, .inl ⟨⟨i, hi⟩, hit⟩⟩)]
  · simp [referenceMemory, reference, fits]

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

private theorem trace_length (base : Addr) (s : Cpu) (b : Reservation) :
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
    refine ⟨final, run, mem, ?_, ?_⟩
    · intro event member direction p n present i
      rcases accesses base s b entry.layout event member direction p n present i with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h.1, .inr (.inr (.inr (.inr h.2)))⟩))
    · intro a apart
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
      rcases accesses base s b entry.layout event observed direction p n present ⟨i, inside⟩ with h | h | h | h
      · exact (peers w member).2 (.inr (.inl (hit ▸ h)))
      · exact (peers w member).2 (.inr (.inr (.inl (hit ▸ h))))
      · exact (peers w member).2 (.inr (.inr (.inr (.inl (hit ▸ h)))))
      · exact (peers w member).2 (.inr (.inr (.inr (.inr (hit ▸ h.2)))))
    obtain ⟨final, run, result, _, _, _, mem, _, _, _⟩ := executes base s b entry
    exact ⟨final, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t b c es et state arg stack dest size count request
    obtain ⟨sf, sr, _⟩ := executes base s b es
    obtain ⟨tf, tr, _⟩ := executes base t c et
    refine ⟨sf, tf, sr, tr, ?_⟩
    have pathEq : path b = path c := by simp [path, Reservation.enough, size, count, request]
    have offset : b.offset = c.offset := by simp [Reservation.offset, count]
    have last : b.last = c.last := by simp [Reservation.last, offset, request]
    simp only [callTrace, pathEq]
    congr 1
    funext i
    simp [eventAt, inputAddr, stateAddr, outputAddr, appendAddress, arg, state, stack, dest, offset, last]
  · intro base s b entry
    obtain ⟨final, run, zero, _, _, _, mem, frame, _, _⟩ := executes base s b entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s b entry
    obtain ⟨final, run, _⟩ := executes base s b entry
    refine ⟨final, run, trace_length base s b ▸ toRuns run, ?_⟩
    rw [trace_length]
    by_cases fits : b.enough <;> simp [path, fits]
  · intro base s b entry
    obtain ⟨final, run, _, _, _, live, _, frame, oracle, _⟩ := executes base s b entry
    exact ⟨final, run, live, oracle, frame⟩

#print axioms equal

end Libp2p.QEvent.X86_64
