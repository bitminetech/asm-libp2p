import Proofs.QAckedX86_64Serial
import Requirements.QAckedX86_64Equal

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement]

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

omit placement in
theorem reference_outside (base : Val) (s : Cpu) (q : QStreamOf.Lookup) (a : Val)
    (stack : ¬ Span (frame s) 112 a)
    (out : q.result ≠ 0 → ¬ Span (flight s q) 8 a) :
    (referenceMemory base s q).read a = s.mem.read a := by
  have self : Span a 1 a := ⟨0, by decide, (BitVec.add_zero _).symm⟩
  have keep (i : Fin 15) (within : i.val < 14) (m : Mem) (v : Val) :
      (m.writeSize .q (slot s i) v).read a = m.read a := by
    refine Agree.writeWord (p := a) (size := 1) (fun _ _ => rfl) ?_ a self
    intro p near inside
    obtain ⟨j, bound, eq⟩ := near
    have zero : j = 0 := by omega
    subst j
    have same : p = a := by simpa using eq
    exact stack (same ▸ subspan (show 8*i.val + 8 ≤ 112 by omega) inside)
  have output : (lookupMemory base s q).read a = (spent base s 8).read a := by
    unfold lookupMemory
    exact keep 6 (by decide) _ _
  have folded (m : Mem) (indices : List (Fin 15)) (inFrame : ∀ i ∈ indices, i.val < 14) :
      (indices.foldl (spill base s) m).read a = m.read a := by
    induction indices generalizing m with
    | nil => rfl
    | cons i is ih =>
      change (is.foldl (spill base s) (spill base s m i)).read a = m.read a
      exact (ih _ (fun j member => inFrame j (List.mem_cons_of_mem _ member))).trans
        (keep i (inFrame i List.mem_cons_self) m _)
  have before : (spent base s 8).read a = s.mem.read a := by
    apply folded
    intro i member
    simp at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases miss : q.result = 0
  · rw [miss_memory base s q miss, output, before]
  · rw [hit_memory base s q miss, ← before, ← output]
    refine Agree.writeWord (p := a) (size := 1) (fun _ _ => rfl) ?_ a self
    intro p near inside
    obtain ⟨j, bound, eq⟩ := near
    have zero : j = 0 := by omega
    subst j
    have same : p = a := by simpa using eq
    exact out miss (same ▸ inside)

private theorem wrapper_span (base : Val) (i : Fin 34) : Span base image.length (site base i) := by
  have fits : ∀ i : Fin 34, offsets[i.val]! < image.length := by
    have concrete : ∀ i : Fin 34, offsets[i.val]! < 104 := by decide +kernel
    intro i
    simpa [image, sites, setup, finish, callDelta, MplexHeader.X86_64.Placement.bytes32] using concrete i
  exact ⟨offsets[i.val]!, fits i, rfl⟩

theorem same_step {base : Val} {s t u : Cpu} {event other : Event}
    (apart : Disjoint base image.length (leaf base) QStreamOf.X86_64.image.length)
    (first : Step base s t event) (second : Step base s u other)
    (samePC : event.1 = other.1) : t = u := by
  cases first with
  | caller i _ pc fetched =>
    cases second with
    | caller j _ _ found =>
      rw [fetched] at found
      rw [Option.some.inj found]
    | callee inside edge =>
      have pos : Span base image.length s.rip := pc.symm ▸ wrapper_span base i
      exact (apart _ (samePC ▸ pos) inside).elim
  | callee inside first =>
    cases second with
    | caller i _ pc _ =>
      have pos : Span base image.length s.rip := pc.symm ▸ wrapper_span base i
      exact (apart _ (samePC.symm ▸ pos) inside).elim
    | callee _ second =>
      cases first with
      | exec _ _ found =>
        cases second with
        | exec _ _ fetched =>
          rw [found] at fetched
          rw [Option.some.inj fetched]

theorem deterministic {base : Val} {s t u : Cpu} {events : List Event}
    (apart : Disjoint base image.length (leaf base) QStreamOf.X86_64.image.length)
    (first : Retires base events s t) (second : Retires base events s u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | next a _ ih =>
    cases second with
    | next b tail =>
      have same := same_step apart a b rfl
      cases same
      exact ih tail

theorem retire_pc {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) {event : Event} (mem : event ∈ events) :
    Span base image.length event.1 ∨ Span (leaf base) QStreamOf.X86_64.image.length event.1 := by
  induction run with
  | done => simp at mem
  | next step _ ih =>
    rcases List.mem_cons.mp mem with eq | next
    · subst event
      cases step with
      | caller i _ pc _ =>
        apply Or.inl
        change Span base image.length _
        rw [show (observed _ instructions[i.val]!).1 = _ from pc]
        exact wrapper_span base i
      | callee mapped _ => exact .inr mapped
    · exact ih next

theorem public_trace (base : Val) (s t : Cpu) (q : QStreamOf.Lookup)
    (state : node s = node t) (input : ack s = ack t) (stack : s.regs.rsp = t.regs.rsp) :
    fullTrace base s q = fullTrace base t q := by
  have sameFrame : frame s = frame t := by unfold frame; rw [stack]
  have sameSlot (i : Fin 15) : slot s i = slot t i := by unfold slot; rw [sameFrame]
  simp only [fullTrace, setupTrace, lookupTrace, finishTrace, sameSlot, input, flight, field, state]
  congr 2
  unfold QStreamOf.X86_64.callTrace
  apply List.map_congr_left
  intro i _
  simp [QStreamOf.X86_64.eventAt, QStreamOf.X86_64.stateAddr, QStreamOf.X86_64.inputAddr,
    QStreamOf.X86_64.outputAddr, state, sameFrame, sameSlot]

end Libp2p.QAcked.X86_64
