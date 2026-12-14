import Proofs.SendsPartialX86_64Properties
import Proofs.SendsPartialX86_64Preserved
import Proofs.SendsPartialX86_64Schedule

namespace Libp2p.SendsPartial.X86_64

open X86
open MplexHeader (Span subspan)
open VarintLength.X86_64 (applyStateWrites)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

private theorem safe_event {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s)
    {event : Event} (member : event ∈ fullTrace base s) {address : Addr}
    (away : ¬ Protected base s address) : EventSafe event address := by
  intro w p n access i hi atByte
  have cover := all_data e member access ⟨i,hi⟩
  rw [atByte] at cover
  rcases cover with frame | out | ⟨_, state | query | ret⟩
  · have cover := subspan (offset := 0) (size := 48) (by decide : 0 + 48 ≤ 56)
      (by simpa only [BitVec.add_zero] using frame)
    exact away (.inr (.inr (.inr (.inl cover))))
  · exact away (.inr (.inr (.inr (.inr (.inr (.inr out))))))
  · exact away (.inr (.inr (.inr (.inr (.inl state)))))
  · exact away (.inr (.inr (.inr (.inr (.inr (.inl query))))))
  · exact away (.inr (.inr (.inr (.inl (slot_frame s 6 (by decide) ret)))))

private theorem peer_leaves_byte (s : Cpu) (writes : List PeerWrite) (a : Addr)
    (apart : ∀ w ∈ writes, a ≠ w.1) :
    (applyStateWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites {s with mem := s.mem.write w.1 w.2} rest).mem.read a = _
    rw [ih _ (fun x hx => apart x (List.mem_cons_of_mem _ hx))]
    exact Mem.read_write_ne _ _ _ _ (apart w List.mem_cons_self)

private theorem common_flags (base : Addr) (s t : Cpu) (shared : PublicAgreement s t) :
    PartialFlags.X86_64.trace (flagsEntry base) (slot s 0) (flagsInput s) =
      PartialFlags.X86_64.trace (flagsEntry base) (slot t 0) (flagsInput t) := by
  obtain ⟨state, query, _, stack, _, enabled, capability, subscription, _⟩ := shared
  have ss : (flagsInput s).state = (flagsInput t).state := state
  have qs : (flagsInput s).query = (flagsInput t).query := query
  have rs : slot s 0 = slot t 0 := by unfold slot frame; rw [stack]
  have os : (flagsInput s).output = (flagsInput t).output := by unfold flagsInput slot frame; rw [stack]
  have zero : (flagsInput s).enabled = 0#64 ↔ (flagsInput t).enabled = 0#64 := enabled
  by_cases off : (flagsInput s).enabled = 0#64
  · simp [PartialFlags.X86_64.trace, PartialFlags.X86_64.path, off, zero.mp off,
      PartialFlags.X86_64.projected, ss, rs, os]
  · have active : (input s).enabled ≠ 0 := off
    obtain ⟨neg, cap⟩ := capability active
    have ca : (flagsInput s).capabilityAddress = (flagsInput t).capabilityAddress := cap
    have negSame : PartialFlags.negotiated (flagsInput s).capability =
        PartialFlags.negotiated (flagsInput t).capability := neg
    have on : (flagsInput t).enabled ≠ 0#64 := fun h => off (zero.mpr h)
    cases supported : PartialFlags.negotiated (flagsInput s).capability with
    | false =>
      have other := negSame.symm.trans supported
      simp [PartialFlags.X86_64.trace, PartialFlags.X86_64.path, off, on, supported, other,
        PartialFlags.X86_64.projected, ss, qs, rs, os, ca]
    | true =>
      have other := negSame.symm.trans supported
      have su : (flagsInput s).subscriptionAddress = (flagsInput t).subscriptionAddress :=
        subscription active supported
      simp [PartialFlags.X86_64.trace, PartialFlags.X86_64.path, off, on, supported, other,
        PartialFlags.X86_64.projected, ss, qs, rs, os, ca, su]

private theorem trace_agrees (base : Addr) (s t : Cpu) (shared : PublicAgreement s t) :
    fullTrace base s = fullTrace base t := by
  have flags := common_flags base s t shared
  obtain ⟨state, query, output, stack, _, _, _, _, topic⟩ := shared
  have slots (i : Nat) : slot s i = slot t i := by unfold slot frame; rw [stack]
  have wrappers : wrapperAccess base s = wrapperAccess base t := by
    funext i
    unfold wrapperAccess
    split <;> simp [slots, topic, output]
  unfold fullTrace
  rw [flags]
  simp only [topicIndexAddr, query, state, slots, wrappers]

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro rights base s entry
    obtain ⟨t, outcome⟩ := serial entry
    exact ⟨t, outcome.run, outcome.result, outcome.memory ▸ final_result base s⟩
  abi := by
    intro rights base s entry
    obtain ⟨t, outcome⟩ := serial entry
    exact ⟨t, outcome.run, outcome.pc, outcome.sp, outcome.live,
      fun r h => Preserved.register outcome.run.kept r h⟩
  memorySafety := by
    intro rights base s entry
    obtain ⟨t, outcome⟩ := serial entry
    exact ⟨t, outcome.run, fun _ seen _ _ _ access i => all_data entry seen access i,
      fun a f o => outcome.memory ▸ final_outside base s a f o⟩
  termination := by
    intro rights base s entry
    obtain ⟨t, outcome⟩ := serial entry
    refine ⟨t, outcome.run, outcome.pc, ?_, fun u other => other.unique outcome.run⟩
    intro event seen hit
    rcases outcome.run.code seen with h | h | h
    · exact entry.returnOutside.1 (hit ▸ h)
    · exact entry.returnOutside.2.1 (hit ▸ h)
    · exact entry.returnOutside.2.2 (hit ▸ h)
  concurrency := by
    intro rights base s entry slots length safe
    obtain ⟨t, outcome⟩ := serial entry
    have allowed (w : PeerWrite) (seen : w ∈ slots.flatten) :
        CodeSafe base w.1 ∧ ∀ e ∈ fullTrace base s, EventSafe e w.1 := by
      have avoid := (safe w seen).2.2
      exact ⟨⟨fun h => avoid (.inl h), fun h => avoid (.inr (.inl h)),
          fun h => avoid (.inr (.inr (.inl h)))⟩, fun _ seen => safe_event entry seen avoid⟩
    obtain ⟨u, replay, agree⟩ := outcome.run.schedule slots length allowed
    refine ⟨t, u, outcome.run, outcome.memory, replay, agree, ?_⟩
    intro a inside
    exact (agree.2 a).trans (peer_leaves_byte t slots.flatten a fun w seen eq =>
      (safe w seen).2.2 (.inr (.inr (.inr (.inr (.inr (.inr (eq ▸ inside))))))))
  publicTrace := by
    intro rights base s t first second agreement
    obtain ⟨sf, srun⟩ := serial first
    obtain ⟨tf, trun⟩ := serial second
    exact ⟨sf, tf, srun.run, trun.run, trace_agrees base s t agreement⟩
  disclosure := by
    intro rights base s entry
    obtain ⟨t, outcome⟩ := serial entry
    exact ⟨t, outcome.run, outcome.memory, outcome.result, Preserved.ambient outcome.run.kept⟩
  timing := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro rights base s entry
    obtain ⟨t, outcome⟩ := serial entry
    exact ⟨t, outcome.run, trace_bound base s⟩
  effects := by
    intro rights base s entry
    obtain ⟨t, outcome⟩ := serial entry
    exact ⟨t, outcome.run, outcome.live, Preserved.ambient outcome.run.kept⟩

end Libp2p.SendsPartial.X86_64
