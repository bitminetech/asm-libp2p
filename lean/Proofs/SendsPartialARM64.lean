import Proofs.SendsPartialARM64Concurrency

namespace Libp2p.SendsPartial.ARM64

open Arm64
open MplexHeader (Span subspan)
open VarintLength.ARM64 (applyStateWrites patchState)

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem instruction_bytes {base : Addr} {s : State} {event : Access}
    (member : event ∈ fullTrace base s) {a : Addr} (inside : Span event.1 4 a) :
    Span base 84 a ∨ Span (flagsEntry base) 96 a ∨ Span (topicEntry base) 28 a := by
  unfold fullTrace at member
  simp only [List.mem_append] at member
  rcases member with ((((prologue | flags) | bridge) | topic) | tail)
  · obtain ⟨j, bound, rfl⟩ := List.mem_map.mp prologue
    have hi := List.mem_range.mp bound
    exact .inl (subspan (offset := 4*j) (by omega) inside)
  · obtain ⟨o, seen, rfl⟩ := List.mem_map.mp flags
    obtain ⟨j, path, rfl⟩ := List.mem_map.mp seen
    have bound : j < 24 := by
      unfold PartialFlags.ARM64.path at path
      split at path <;> try split at path
      all_goals simp at path <;> omega
    exact .inr (.inl (subspan (offset := 4*j) (by omega) inside))
  · obtain ⟨j, path, rfl⟩ := List.mem_map.mp bridge
    have bound : j < 10 := by simp at path; omega
    exact .inl (subspan (offset := 4*j) (by omega) inside)
  · obtain ⟨j, path, rfl⟩ := List.mem_map.mp topic
    have bound : j < 7 := by simp [TopicAt.ARM64.path] at path; omega
    exact .inr (.inr (subspan (offset := 4*j) (by omega) inside))
  · obtain ⟨j, path, rfl⟩ := List.mem_map.mp tail
    have bound := List.mem_range.mp path
    exact .inl (subspan (offset := 4*(j+10)) (by omega) inside)

private theorem safe_event {base : Addr} {s : State} (entry : Entry base s) {event : Access}
    (member : event ∈ fullTrace base s) {address : Addr} (away : ¬ Protected base s address) :
    PeerSafe event address := by
  constructor
  · intro inside
    rcases instruction_bytes member inside with h | h | h
    · exact away (.inl h)
    · exact away (.inr (.inl h))
    · exact away (.inr (.inr (.inl h)))
  · intro p n w seen ⟨i, bound, value⟩
    have cover := all_data entry member seen ⟨i, bound⟩
    rw [← value] at cover
    rcases cover with frame | output | ⟨_, state | query⟩
    · exact away (.inr (.inr (.inr (.inr (.inl frame)))))
    · exact away (.inr (.inr (.inr (.inr (.inr (.inr (.inr output)))))))
    · exact away (.inr (.inr (.inr (.inr (.inr (.inl state))))))
    · exact away (.inr (.inr (.inr (.inr (.inr (.inr (.inl query)))))))

private theorem peer_leaves_byte (s : State) (writes : List PeerWrite) (a : Addr)
    (apart : ∀ w ∈ writes, a ≠ w.1) :
    (applyStateWrites s writes).mem.cells a = s.mem.cells a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells a = _
    rw [ih _ (fun x hx => apart x (List.mem_cons_of_mem _ hx))]
    change (s.mem.write8 w.1 w.2).cells a = _
    simp [Memory.write8, apart w List.mem_cons_self]

private theorem common_flags (base : Addr) (s t : State) (shared : PublicAgreement s t) :
    PartialFlags.ARM64.trace (flagsEntry base) (flagsInput s) =
      PartialFlags.ARM64.trace (flagsEntry base) (flagsInput t) := by
  obtain ⟨state, query, _, stack, enabled, capability, subscription, _⟩ := shared
  have ss : (flagsInput s).state = (flagsInput t).state := state
  have qs : (flagsInput s).query = (flagsInput t).query := query
  have os : (flagsInput s).output = (flagsInput t).output := by unfold flagsInput slot frame; rw [stack]
  have zero : (flagsInput s).enabled = 0#64 ↔ (flagsInput t).enabled = 0#64 := enabled
  by_cases off : (flagsInput s).enabled = 0#64
  · simp [PartialFlags.ARM64.trace, PartialFlags.ARM64.path, off, zero.mp off,
      PartialFlags.ARM64.projected, ss, os]
  · have active : (input s).enabled ≠ 0 := off
    obtain ⟨neg, cap⟩ := capability active
    have ca : (flagsInput s).capabilityAddress = (flagsInput t).capabilityAddress := cap
    have negSame : PartialFlags.negotiated (flagsInput s).capability =
        PartialFlags.negotiated (flagsInput t).capability := neg
    have on : (flagsInput t).enabled ≠ 0#64 := fun h => off (zero.mpr h)
    cases supported : PartialFlags.negotiated (flagsInput s).capability with
    | false =>
      have other := negSame.symm.trans supported
      simp [PartialFlags.ARM64.trace, PartialFlags.ARM64.path, off, on, supported, other,
        PartialFlags.ARM64.projected, ss, qs, os, ca]
    | true =>
      have other := negSame.symm.trans supported
      have su : (flagsInput s).subscriptionAddress = (flagsInput t).subscriptionAddress :=
        subscription active supported
      simp [PartialFlags.ARM64.trace, PartialFlags.ARM64.path, off, on, supported, other,
        PartialFlags.ARM64.projected, ss, qs, os, ca, su]

private theorem trace_agrees (base : Addr) (s t : State) (shared : PublicAgreement s t) :
    fullTrace base s = fullTrace base t := by
  have flags := common_flags base s t shared
  obtain ⟨state, query, output, stack, _, _, _, topic⟩ := shared
  have slots (i : Nat) : slot s i = slot t i := by unfold slot frame; rw [stack]
  have wrappers : wrapperAccess base s = wrapperAccess base t := by
    funext i
    unfold wrapperAccess
    split <;> simp [slots, topic, output]
  simp only [fullTrace, flags, topicIndexAddr, query, state, slots, wrappers]

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s entry
    obtain ⟨t, run, result, memory, _⟩ := execute entry
    exact ⟨t, run, result, memory ▸ final_result s⟩
  abi := by
    intro base s entry
    obtain ⟨t, run, _, _, pc, sp, live, fp, lr, regs, _, _⟩ := execute entry
    exact ⟨t, run, pc, sp, live, fp, lr, regs⟩
  memorySafety := by
    intro base s entry
    obtain ⟨t, run, _, memory, _⟩ := execute entry
    exact ⟨t, run, fun _ member _ _ _ seen i => all_data entry member seen i,
      fun a f o => memory ▸ final_outside s a f o, fun a => memory ▸ final_permissions s a⟩
  termination := by
    intro base s entry
    obtain ⟨t, run, _, _, pc, _⟩ := execute entry
    refine ⟨t, run, pc, ?_, fun u other => other.unique run⟩
    intro event member hit
    rcases run.code member with h | h | h
    · exact entry.returnOutside.1 (hit ▸ h)
    · exact entry.returnOutside.2.1 (hit ▸ h)
    · exact entry.returnOutside.2.2 (hit ▸ h)
  concurrency := by
    intro base s entry slots length allowed
    obtain ⟨t, run, _, memory, _⟩ := execute entry
    have safe w (seen : w ∈ slots.flatten) event (member : event ∈ fullTrace base s) :=
      safe_event entry member (allowed w seen).2
    refine ⟨t, run, memory, run.schedule slots length safe, ?_⟩
    intro a inOutput
    apply peer_leaves_byte
    intro w seen hit
    have overlap : Span (outputAddr s) 8 w.1 := hit ▸ inOutput
    exact (allowed w seen).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr overlap)))))))
  publicTrace := by
    intro base s t initial next shared
    obtain ⟨u, left, _⟩ := execute initial
    obtain ⟨v, right, _⟩ := execute next
    exact ⟨u, v, left, right, trace_agrees base s t shared⟩
  disclosure := by
    intro base s entry
    obtain ⟨t, run, status, memory, _, _, _, _, _, _, _, ambient⟩ := execute entry
    exact ⟨t, run, memory, status, ambient⟩
  timing := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨t, run, _⟩ := execute entry
    exact ⟨t, run, trace_bound base s⟩
  effects := by
    intro base s entry
    obtain ⟨t, run, _, _, _, _, _, _, _, _, trace, ambient⟩ := execute entry
    exact ⟨t, run, trace, ambient⟩

end Libp2p.SendsPartial.ARM64
