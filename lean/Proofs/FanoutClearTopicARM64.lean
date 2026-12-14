import Proofs.FanoutClearTopicARM64Footprint
import Proofs.FanoutClearTopicARM64Frame
import Proofs.FanoutClearTopicARM64Schedule

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private theorem outsideExpected {base : Addr} {s t : State} (h : Header base s t (input s).peers)
    (a : Addr) (outside : ¬ Span (frame s) 80 a) :
    (finished base s t).mem.cells a = (expectedMemory s).cells a := by
  have same (p : Addr) (inside : Span a 1 p) : p = a := by
    obtain ⟨j, fit, addr⟩ := inside
    have zero : j = 0 := by omega
    simpa [zero] using addr
  exact finalMemoryOutside h (p := a) (n := 1)
    (fun p hp frame => outside (same p hp ▸ frame)) a ⟨0, by decide, by simp⟩

private theorem safeEvent {base : Addr} {s : State} (e : Entry base s)
    {event : Access} (seen : event ∈ fullTrace base s)
    {a : Addr} (outside : ¬ Protected base s a) : PeerSafe event a := by
  constructor
  · intro hit
    exact outside ((traceCode seen hit).elim Or.inl (fun callee => Or.inr (Or.inl callee)))
  · intro p n w touched hit
    obtain ⟨_, data⟩ := traceData e seen touched hit
    exact outside (dataProtected e data)

private theorem patchesKeep (s : State) (writes : List PeerWrite) (a : Addr)
    (apart : ∀ w ∈ writes, a ≠ w.1) : (applyStateWrites s writes).mem.cells a = s.mem.cells a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (VarintLength.ARM64.patchState s w.1 w.2) rest).mem.cells a = _
    rw [ih _ (fun q h => apart q (List.mem_cons_of_mem _ h))]
    change (s.mem.write8 w.1 w.2).cells a = _
    simp [Memory.write8, apart w List.mem_cons_self]

private theorem flatLength (base : Addr) (s : State) (ns : List Nat) :
    (ns.flatMap (iteration base s)).length ≤ 29 * ns.length := by
  induction ns with
  | nil => simp
  | cons n rest ih =>
    have visits : (iteration base s n).length ≤ 29 := by
      cases marked : member ((input s).flags n) <;>
        simp [iteration, nestedTrace, PeerTopicAt.ARM64.path, marked]
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

private theorem traceLength (base : Addr) (s : State) :
    (fullTrace base s).length ≤ 16 + 29*(input s).peers := by
  have bound := flatLength base s (List.range (input s).peers)
  simp only [List.length_range] at bound
  simp only [fullTrace, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  omega

private theorem traceAgreement {s t : State} (base : Addr) (agreement : PublicAgreement s t) :
    fullTrace base s = fullTrace base t := by
  obtain ⟨state, query, stack, peers, count, rows⟩ := agreement
  have slots (i : Nat) : slot s i = slot t i := by unfold slot frame; rw [stack]
  have nested : nestedTrace base s = nestedTrace base t := by
    simp only [nestedTrace, slots, state]
  have same (n i : Nat) (flags : i = 18 ∨ i = 22 → (input s).flagsAddress n = (input t).flagsAddress n) :
      access base s n i = access base t n i := by
    unfold access
    congr 1
    split <;> try simp only [slots, state, query, count]
    all_goals first
    | rw [flags (Or.inl rfl)]
    | rw [flags (Or.inr rfl)]
  have entryTrace : (List.range 8).map (access base s 0) = (List.range 8).map (access base t 0) := by
    apply List.map_congr_left
    intro i h
    have small := List.mem_range.mp h
    exact same 0 i (fun impossible => False.elim (by omega))
  have suffix : [8,9,10,28,29,30,31,32].map (access base s 0) =
      [8,9,10,28,29,30,31,32].map (access base t 0) := by
    apply List.map_congr_left
    intro i h
    simp at h
    exact same 0 i (fun impossible => False.elim (by omega))
  have body (n : Nat) (h : n < (input s).peers) : iteration base s n = iteration base t n := by
    obtain ⟨flagAddress, membership⟩ := rows n h
    have wraps : access base s n = access base t n := funext (fun i => same n i (fun _ => flagAddress))
    simp only [iteration, membership, wraps, nested]
  have loops (xs : List Nat) (bound : ∀ n ∈ xs, n < (input s).peers) :
      xs.flatMap (iteration base s) = xs.flatMap (iteration base t) := by
    induction xs with
    | nil => rfl
    | cons n rest ih =>
      simp only [List.flatMap_cons]
      rw [body n (bound _ List.mem_cons_self), ih (fun i hi => bound i (List.mem_cons_of_mem _ hi))]
  unfold fullTrace
  rw [entryTrace, suffix, ← peers, loops _ (fun _ h => List.mem_range.mp h)]

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s entry
    obtain ⟨t, run, last⟩ := serial entry
    exact ⟨finished base s t, run, (finalStatus last).1, finalCount entry last, outsideExpected last⟩
  abi := by
    intro base s entry
    obtain ⟨t, run, last⟩ := serial entry
    obtain ⟨_, pc, sp, running, fp, lr, _⟩ := finalStatus last
    exact ⟨finished base s t, run, pc, sp, running.trans entry.running.symm, fp, lr, finalRegisters last⟩
  memorySafety := by
    intro base s entry
    obtain ⟨t, run, last⟩ := serial entry
    exact ⟨finished base s t, run, fun _ observed _ _ _ used i =>
      traceData entry observed used ⟨i.val,i.isLt,rfl⟩,
      fun _ away unchanged => finalUntouched last away unchanged, finalPerm last⟩
  termination := by
    intro base s entry
    obtain ⟨t, run, last⟩ := serial entry
    refine ⟨finished base s t, run, (finalStatus last).2.1, ?_,
      fun _ other => other.deterministic entry run⟩
    intro event seen early
    have byte : Span event.1 4 event.1 := ⟨0, by decide, by simp⟩
    rcases traceCode seen byte with code | leaf
    · exact entry.returnOutside.1 (early ▸ code)
    · exact entry.returnOutside.2 (early ▸ leaf)
  concurrency := by
    intro base s entry slots length grant
    obtain ⟨t, run, _⟩ := serial entry
    exact ⟨finished base s t, run, run.schedule slots length
      (fun w hw _ he => safeEvent entry he (grant w hw).2),
      fun a inRegion => patchesKeep _ _ a (fun w seen apart =>
        (grant w seen).2 (apart ▸ inRegion))⟩
  publicTrace := by
    intro base s t first second shared
    obtain ⟨u, l, _⟩ := serial first
    obtain ⟨v, r, _⟩ := serial second
    exact ⟨finished base s u, finished base t v, l, r, traceAgreement base shared⟩
  disclosure := by
    intro base s entry
    obtain ⟨t, run, last⟩ := serial entry
    exact ⟨finished base s t, run, outsideExpected last, (finalStatus last).1, finalAmbient last⟩
  timing := by
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨t, run, _⟩ := serial entry
    exact ⟨finished base s t, run, traceLength base s⟩
  effects := by
    intro base s entry
    obtain ⟨t, run, last⟩ := serial entry
    exact ⟨finished base s t, run, (finalStatus last).2.2.2.2.2.2, finalAmbient last⟩

end Libp2p.FanoutClearTopic.ARM64
