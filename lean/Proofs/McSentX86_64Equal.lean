import Proofs.McSentX86_64Frame
import Proofs.McSentX86_64Schedule
import Requirements.McSentX86_64Equal

namespace Libp2p.McSent.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq writeN_outside read_write_word)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

private theorem toRuns {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) : Runs base events.length s t := by
  induction run with
  | done => exact .refl _
  | next one rest ih =>
    cases one with
    | exec i running fetched => exact .step running fetched ih

private theorem steps_deterministic (base : Val) {n : Nat} {s left right : Cpu}
    (a : Runs base n s left) (b : Runs base n s right) : left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step running fetched tail ih =>
    cases b with
    | step _ other rest =>
      rw [fetched] at other
      cases other
      exact ih rest

private theorem slot_byte {base : Val} {s : Cpu} {bytes peers : Nat}
    (entry : Entry base s bytes peers) (i : Fin 8) :
    InState s bytes (slotAddr s + BitVec.ofNat 64 i.val) := by
  have fit := (offset_fits entry.geometry).2
  refine ⟨⟨counterOffset (peerSlot s) + i.val, by have := i.isLt; omega⟩, ?_⟩
  simp [slotAddr, counterPtr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem accesses {base : Val} {s : Cpu} {bytes peers : Nat} (e : Entry base s bytes peers)
    {event : Event} (seen : event ∈ callTrace base s) {direction : Bool} {p : Val} {n : Nat}
    (present : (direction, p, n) ∈ event.2) (i : Fin n) :
    InState s bytes (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨
      InStack s (p + BitVec.ofNat 64 i.val) ∨ InOutput s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp seen
  dsimp only [eventAt] at present
  split at present
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at present
  all_goals obtain ⟨_, rfl, rfl⟩ := present
  · exact .inr (.inl ⟨⟨i.val, by have := i.isLt; unfold queryBytes; omega⟩, rfl⟩)
  · refine .inr (.inl ⟨⟨8 + i.val, by have := i.isLt; unfold queryBytes; omega⟩, ?_⟩)
    change (queryAddr s + 8#64) + BitVec.ofNat 64 i.val = queryAddr s + BitVec.ofNat 64 (8 + i.val)
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  · exact .inl (slot_byte e i)
  · exact .inl (slot_byte e i)
  · exact .inr (.inr (.inr ⟨i, rfl⟩))
  · exact .inr (.inr (.inl ⟨i, rfl⟩))

private theorem memoryFrame (s : Cpu) (a : Val) (apart : ¬WriteAllowed s a) :
    (finalMemory s).read a = s.mem.read a := by
  unfold finalMemory
  rw [show (stateAfter s).writeSize .q (outAddr s) (outValue s) =
    (stateAfter s).writeN (outAddr s) (outValue s) 8 from rfl]
  rw [writeN_outside _ _ _ _ _ (fun i fit hit => apart (.inl ⟨⟨i, fit⟩, hit⟩))]
  unfold stateAfter
  by_cases yes : sends s
  · rw [if_pos yes]
    apply writeN_outside
    intro i fit hit
    exact apart (.inr ⟨yes, ⟨⟨i, fit⟩, hit⟩⟩)
  · rw [if_neg yes]

private theorem traceAgreement (base : Val) (s t : Cpu)
    (entry : entryAddr s = entryAddr t) (query : queryAddr s = queryAddr t)
    (out : outAddr s = outAddr t) (stack : s.regs.rsp = t.regs.rsp) (peer : peerSlot s = peerSlot t)
    (allowed : sends s ↔ sends t) :
    callTrace base s = callTrace base t := by
  have slot : slotAddr s = slotAddr t := by simp [slotAddr, entry, peer]
  have event : eventAt base s = eventAt base t := by
    funext i
    simp only [eventAt]
    split <;> simp_all
  unfold callTrace path
  rw [event]
  by_cases yes : sends s
  · simp [yes, allowed.mp yes]
  · have no : ¬sends t := fun h => yes (allowed.mpr h)
    simp [yes, no]

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s bytes peers entry
    obtain ⟨run, mem, status, _⟩ := sequential entry
    exact ⟨_, run, status, by rw [mem]; exact read_write_word _ _ _⟩
  · intro base s bytes peers entry
    obtain ⟨run, _, _, pc, sp, live⟩ := sequential entry
    exact ⟨_, run, pc, sp, live, fun r keep => (rollFrame s (path s) r keep).1⟩
  · intro base s bytes peers entry
    obtain ⟨run, mem, _⟩ := sequential entry
    refine ⟨_, run, mem, fun _ seen _ _ _ present i => accesses entry seen present i, ?_⟩
    intro a apart
    rw [mem]
    exact memoryFrame s a apart
  · intro base s bytes peers entry
    obtain ⟨run, _, _, pc, _⟩ := sequential entry
    have actual : Runs base (path s).length s (roll s (path s)) := by
      simpa only [callTrace, List.length_map] using toRuns run
    refine ⟨_, run, actual, pc, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event seen
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp seen
    have fit : i < offsets.length := by
      by_cases permitted : sends s <;> simp [path, permitted] at member <;> simp [offsets] <;> omega
    have present := List.getElem_mem (l := offsets) fit
    simpa only [eventAt, getElem!_pos offsets i fit] using (entry.returnOutside offsets[i] present).symm
  · intro base s bytes peers entry slots size peerWrites
    have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < image.length) :
        base + BitVec.ofNat 64 i ≠ w.1 := by
      intro hit
      exact (peerWrites w member).2 (.inl ⟨⟨i, inside⟩, hit.symm⟩)
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
        (direction : Bool) (p : Val) (n : Nat) (present : (direction, p, n) ∈ event.2)
        (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
      intro hit
      exact (peerWrites w member).2 (.inr (hit ▸ accesses entry observed present ⟨i, inside⟩))
    obtain ⟨run, mem, result, _⟩ := sequential entry
    exact ⟨_, run, mem, result, retires_schedule run slots size code data⟩
  · intro base s t bytes peers es et state query output stack peer allow
    exact ⟨_, _, (sequential es).1, (sequential et).1,
      traceAgreement base s t state query output stack peer allow⟩
  · intro base s bytes peers entry
    obtain ⟨run, mem, result, _⟩ := sequential entry
    exact ⟨_, run, mem, result, (rollFrame s (path s) .rbx (by simp [clobbered])).2.1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s bytes peers entry
    obtain ⟨run, _⟩ := sequential entry
    have actual : Runs base (path s).length s (roll s (path s)) := by
      simpa only [callTrace, List.length_map] using toRuns run
    refine ⟨_, run, actual, ?_⟩
    by_cases yes : sends s <;> simp [callTrace, path, yes]
  · intro base s bytes peers entry
    obtain ⟨run, _, _, _, _, live⟩ := sequential entry
    have frame := (rollFrame s (path s) .rbx (by simp [clobbered])).2
    exact ⟨_, run, live, frame.2, frame.1⟩
end Libp2p.McSent.X86_64
