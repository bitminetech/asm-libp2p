import Proofs.OutDropX86_64Access

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem observedPC (s : Cpu) (inst : Instr) : (VarintPut.X86_64.observe s inst).pc = s.rip := by
  unfold VarintPut.X86_64.observe
  split <;> rfl

theorem wrapperPC (s : Cpu) (inst : Instr) : (observe s inst).pc = s.rip := by
  unfold observe
  split
  · rfl
  · exact observedPC _ _

theorem wrapperBounds : ∀ i : Fin 29, offsets[i.val]! < image.length := by decide +kernel

theorem copyBounds : ∀ i : Copy.X86_64.Site,
    Copy.X86_64.offsets[i.val] < Copy.X86_64.image.length := by decide +kernel

theorem location {base : Val} {s t : Cpu} {event : Observation} (edge : Step base s t event) :
    Span base image.length event.pc ∨ Span (callee base) Copy.X86_64.image.length event.pc := by
  cases edge with
  | wrapper i pc _ _ =>
    exact .inl ⟨offsets[i.val]!, wrapperBounds i, (wrapperPC _ _).trans pc⟩
  | copy i pc _ _ =>
    exact .inr ⟨Copy.X86_64.offsets[i.val], copyBounds i, (observedPC _ _).trans pc⟩

theorem beforeReturn {base : Val} {s u v : Cpu} {events : List Observation} (e : Entry base s)
    (run : Retires base events u v) (event : Observation) (h : event ∈ events) :
    event.pc ≠ s.mem.readSize .q s.regs.rsp := by
  induction run with
  | done => cases h
  | next first _ ih =>
    rcases List.mem_cons.mp h with rfl | inside
    · intro eq
      have loc := location first
      rw [eq] at loc
      exact loc.elim e.callerReturn.1 e.callerReturn.2
    · exact ih inside

theorem provenance {base : Val} {s t : Cpu} {event : Observation} (edge : Step base s t event) :
    (∃ i : Fin 29, fetch base s = some instructions[i.val]! ∧
      t = step instructions[i.val]! s ∧ Span base image.length s.rip) ∨
    (∃ i : Copy.X86_64.Site, Copy.X86_64.fetch (callee base) s = some Copy.X86_64.instructions[i.val]! ∧
      t = step Copy.X86_64.instructions[i.val]! s ∧ Span (callee base) Copy.X86_64.image.length s.rip) := by
  cases edge with
  | wrapper i pc _ fetched =>
    exact .inl ⟨i, fetched, rfl, offsets[i.val]!, wrapperBounds i, pc⟩
  | copy i pc _ fetched =>
    exact .inr ⟨i, fetched, rfl, Copy.X86_64.offsets[i.val], copyBounds i, pc⟩

theorem uniqueStep {base : Val} {u s t v : Cpu} {event : Observation} (e : Entry base u)
    (one : Step base s t event) (two : Step base s v event) : t = v := by
  rcases provenance one with ⟨_, x, ht, a⟩ | ⟨_, x, ht, a⟩ <;>
    rcases provenance two with ⟨_, y, hv, b⟩ | ⟨_, y, hv, b⟩
  · rw [ht, hv, Option.some.inj (x.symm.trans y)]
  · exact (e.codeSeparate _ a b).elim
  · exact (e.codeSeparate _ b a).elim
  · rw [ht, hv, Option.some.inj (x.symm.trans y)]

theorem uniqueRun {base : Val} {u s t v : Cpu} {events : List Observation} (e : Entry base u)
    (one : Retires base events s t) (two : Retires base events s v) : t = v := by
  induction one generalizing v with
  | done => cases two; rfl
  | next first _ ih =>
    cases two with
    | next second tail =>
      cases uniqueStep e first second
      exact ih tail

theorem terminationClaim : TerminationClaim := by
  intro base s e
  obtain ⟨t, run, _, abi, _⟩ := serial e
  exact ⟨t, run, abi.1, beforeReturn e run, fun _ other => uniqueRun e other run⟩

theorem timingClaim : TimingClaim := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro base s e
  obtain ⟨t, run, _⟩ := serial e
  refine ⟨t, run, ?_⟩
  unfold trace
  split
  · simp; omega
  split
  · simp; omega
  have bound := Copy.X86_64.callLength (calleeState base s)
  have small : length s - count s < 2^64 := by
    have : length s < 2^64 := (s.mem.readSize .q (state s)).isLt
    omega
  rw [descriptor] at bound
  change _ ≤ 38 + 8 * (BitVec.ofNat 64 (length s - count s)).toNat at bound
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at bound
  simp only [Copy.X86_64.Trace, Copy.X86_64.logEventsLength, List.length_append,
    List.length_map, List.length_range, List.length_cons, List.length_nil]
  omega

theorem publicTraceClaim : PublicTraceClaim := by
  intro base s t es et inp st sp len cnt
  obtain ⟨u, left, _⟩ := serial es
  obtain ⟨v, right, _⟩ := serial et
  have job : Copy.X86_64.readJob (calleeState base s) =
      Copy.X86_64.readJob (calleeState base t) := by
    have counter : s.mem.readSize .q (input s) = t.mem.readSize .q (input t) :=
      BitVec.eq_of_toNat_eq cnt
    rw [descriptor, descriptor, counter, len, cnt]
  have frameEq : frame s = frame t := by rw [frame, frame, sp]
  have slots (i : Nat) : slot s i = slot t i := by rw [slot, slot, frameEq]
  obtain ⟨_, _, _, _, same⟩ := Copy.X86_64.publicTraceClaim _ _ _ _ _ _ _
    (copyEntry es) (copyEntry et) job (slots 1) (slots 7) (congrArg (fun p => p + 8#64) st) frameEq
  refine ⟨u, v, left, right, ?_⟩
  have edge : wrapperEvent base s = wrapperEvent base t := by
    funext i
    unfold wrapperEvent
    simp only [inp, sp, st, frameEq, slots]
  rw [trace, trace, len, cnt, edge, same]

end Libp2p.OutDrop.X86_64
