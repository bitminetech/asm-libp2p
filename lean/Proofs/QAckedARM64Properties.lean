import Proofs.QAckedARM64Return

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (ambient write8_perm)

variable [placement : Placement]

set_option maxHeartbeats 3000000

omit placement in
theorem reference_outside (s : State) (q : QStreamOf.Lookup) (a : Val)
    (stack : ¬ Span (frame s) 112 a)
    (out : q.result ≠ 0 → ¬ Span (flight s q) 8 a) :
    (referenceMemory s q).cells a = s.mem.cells a := by
  have singleton : Span a 1 a := ⟨0, by decide, (BitVec.add_zero _).symm⟩
  have only (p : Val) (h : Span a 1 p) : p = a := by
    obtain ⟨k, bound, eq⟩ := h
    have zero : k = 0 := by omega
    subst k
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using eq
  have frameAgree : Agree (lookupMemory s q) s.mem a 1 :=
    lookup_agree s q (by intro p here there; exact stack (only p here ▸ there))
  by_cases miss : q.result = 0
  · rw [reference_miss s q miss]
    exact frameAgree _ singleton
  · rw [reference_hit s q miss]
    apply (Agree.write64 frameAgree _ _ singleton)
    intro p here there
    exact out miss (only p here ▸ there)

omit placement in
theorem reference_perm (s : State) (q : QStreamOf.Lookup) (a : Val) :
    (referenceMemory s q).perm a = s.mem.perm a := by
  have preserves (m : Memory) (p v : Val) : (m.write64 p v).perm a = m.perm a := by
    simp only [Memory.write64, write8_perm]
  have spills (m : Memory) (is : List (Fin 14)) :
      (is.foldl (spill s) m).perm a = m.perm a := by
    induction is generalizing m with
    | nil => rfl
    | cons i is ih =>
      change (is.foldl (spill s) (spill s m i)).perm a = _
      rw [ih]
      exact preserves m _ _
  have before : (lookupMemory s q).perm a = s.mem.perm a := by
    rw [lookupMemory, preserves]
    exact spills s.mem _
  by_cases miss : q.result = 0
  · rw [reference_miss s q miss]
    exact before
  · rw [reference_hit s q miss, preserves]
    exact before

theorem same_step {base : Val} {s t u : State} {event other : Access}
    (apart : Disjoint base 128 (leaf base) 92)
    (first : Step base s t event) (second : Step base s u other)
    (samePC : event.1 = other.1) : t = u := by
  cases first with
  | caller i _ pc fetch _ =>
    cases second with
    | caller j _ _ other _ =>
      rw [fetch] at other
      rw [Option.some.inj other]
    | callee mapped edge =>
      have atWrapper : Span base 128 (observed s instructions[i.val]!).1 :=
        ⟨4 * i.val, by have := i.isLt; omega, pc⟩
      exact (apart _ (samePC ▸ atWrapper) mapped).elim
  | callee mapped first =>
    cases second with
    | caller i _ pc _ _ =>
      have atWrapper : Span base 128 (observed s instructions[i.val]!).1 :=
        ⟨4 * i.val, by have := i.isLt; omega, pc⟩
      exact (apart _ (samePC.symm ▸ atWrapper) mapped).elim
    | callee _ second =>
      cases first with
      | exec _ found _ _ =>
        cases second with
        | exec _ other _ _ =>
          rw [found] at other
          rw [Option.some.inj other]

theorem deterministic {base : Val} {s t u : State} {events : List Access}
    (apart : Disjoint base 128 (leaf base) 92)
    (first : Retires base events s t) (second : Retires base events s u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | next a _ ih =>
    cases second with
    | next b tail =>
      have same := same_step apart a b rfl
      cases same
      exact ih tail

theorem retire_pc {base : Val} {s t : State} {events : List Access}
    (run : Retires base events s t) {event : Access} (mem : event ∈ events) :
    Span base 128 event.1 ∨ Span (leaf base) 92 event.1 := by
  induction run with
  | done => simp at mem
  | next step _ ih =>
    rcases List.mem_cons.mp mem with eq | next
    · subst event
      cases step with
      | caller i _ pc _ _ => exact .inl ⟨4 * i.val, by have := i.isLt; omega, pc⟩
      | callee mapped _ => exact .inr mapped
    · exact ih next

theorem public_trace (base : Val) (s t : State) (q : QStreamOf.Lookup)
    (state : node s = node t) (input : ack s = ack t) (stack : s.sp = t.sp) :
    fullTrace base s q = fullTrace base t q := by
  have sameFrame : frame s = frame t := by unfold frame; rw [stack]
  have sameSlot (i : Fin 14) : slot s i = slot t i := by unfold slot; rw [sameFrame]
  simp only [fullTrace, setupTrace, lookupTrace, finish_trace, updateTrace, restoreTrace,
    pair, sameSlot, input, flight, field, state]

end Libp2p.QAcked.ARM64
