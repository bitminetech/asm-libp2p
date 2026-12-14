import Proofs.GossipInReadyX86_64Properties
import Proofs.GossipInReadyX86_64Frame
import Proofs.GossipInReadyX86_64Schedule
import Proofs.GossipInReadyX86_64Unique

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

open VarintLength.X86_64 (applyStateWrites)

private theorem safe_event {rights base s} (e : Entry rights base s)
    {event : Event} (member : event ∈ fullTrace base s) {a : Addr}
    (away : ¬ Protected base s a) : EventSafe event a := by
  intro w p n access i hi atByte
  have cover := all_data e member access ⟨i,hi⟩
  rw [atByte] at cover
  apply away
  right; right; right
  rcases cover with frame | inbound | flags | ⟨_, state | query | ret⟩
  · exact .inl (subspan (offset := 0) (size := 48) (by decide : 0 + 48 ≤ 56)
      (by simpa only [BitVec.add_zero] using frame))
  · exact .inr (.inl (subspan (peerFieldsWithin e.layout).2 inbound))
  · exact .inr (.inl (subspan (peerFieldsWithin e.layout).1 flags))
  · exact .inr (.inl state)
  · exact .inr (.inr query)
  · exact .inl (slot_frame s 6 (by decide) ret)

private theorem preserves (s : Cpu) (writes : List PeerWrite) (a : Addr)
    (apart : ∀ w ∈ writes, a ≠ w.1) :
    (applyStateWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites {s with mem := s.mem.write w.1 w.2} rest).mem.read a = _
    rw [ih _ (fun x hx => apart x (List.mem_cons_of_mem _ hx))]
    exact Mem.read_write_ne _ _ _ _ (apart w List.mem_cons_self)

private theorem trace_agrees (base : Addr) (s t : Cpu) (shared : PublicAgreement s t) :
    fullTrace base s = fullTrace base t := by
  obtain ⟨state, query, stack, _, stream, peer⟩ := shared
  have slots (i : Nat) : slot s i = slot t i := by unfold slot frame; rw [stack]
  have flags : (input s).flagsAddress = (input t).flagsAddress := by
    unfold Input.flagsAddress
    change address (stateAddr s) _ = address (stateAddr t) _
    rw [state, peer]
  have inbound : (input s).inboundAddress = (input t).inboundAddress := by
    unfold Input.inboundAddress
    change address (stateAddr s) _ = address (stateAddr t) _
    rw [state, peer]
  have wrappers : wrapperAccess base s = wrapperAccess base t := by
    funext i
    unfold wrapperAccess
    split <;> simp [slots, query, streamFieldAddress, state, stream, flags, inbound]
  simp only [fullTrace, streamTrace, peerTrace, query, state, slots, wrappers]

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro rights base s e
    obtain ⟨t, run, _, _, _, result, memory⟩ := execute e
    exact ⟨t, run, result, memory.symm ▸ final_result base s⟩
  abi := by
    intro rights base s e
    obtain ⟨t, run, pc, live, sp, _, _⟩ := execute e
    refine ⟨t, run, pc, sp, live, ?_⟩
    intro reg saved
    have h := Retires.quiet run |>.2.1
    simp only [quietRegisters, List.cons.injEq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at saved
    rcases saved with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Regs.get] <;> grind
  memorySafety := by
    intro rights base s e
    obtain ⟨t, run, _, _, _, _, memory⟩ := execute e
    refine ⟨t, run, fun _ seen _ _ _ access i => all_data e seen access i, ?_⟩
    rw [memory]
    exact final_outside base s
  termination := by
    intro rights base s e
    obtain ⟨t, run, pc, _⟩ := execute e
    refine ⟨t, run, pc, ?_, fun u other => Retires.unique other run⟩
    intro event seen hit
    rcases Retires.code run seen with h | h | h
    · exact e.returnOutside.1 (hit ▸ h)
    · exact e.returnOutside.2.2 (hit ▸ h)
    · exact e.returnOutside.2.1 (hit ▸ h)
  concurrency := by
    intro rights base s e slots length safe
    obtain ⟨t, run, _, _, _, _, memory⟩ := execute e
    have allowed (w : PeerWrite) (seen : w ∈ slots.flatten) :
        CodeSafe base w.1 ∧ ∀ o ∈ fullTrace base s, EventSafe o w.1 := by
      have avoid := (safe w seen).2.2
      exact ⟨⟨fun h => avoid (.inl h), fun h => avoid (.inr (.inl h)),
          fun h => avoid (.inr (.inr (.inl h)))⟩, fun _ hit => safe_event e hit avoid⟩
    obtain ⟨u, replay, agree⟩ := Retires.schedule run slots length allowed
    refine ⟨t, u, run, memory, replay, agree, ?_⟩
    intro a inside
    exact (agree.2 a).trans (preserves t slots.flatten a fun w seen eq =>
      (safe w seen).2.2 (.inr (.inr (.inr (.inr (.inl (eq ▸ inside)))))))
  publicTrace := by
    intro rights base s t first second agreement
    obtain ⟨sf, srun, _⟩ := execute first
    obtain ⟨tf, trun, _⟩ := execute second
    exact ⟨sf, tf, srun, trun, trace_agrees base s t agreement⟩
  disclosure := by
    intro rights base s e
    obtain ⟨t, run, _, _, _, result, memory⟩ := execute e
    exact ⟨t, run, memory, result, (Retires.quiet run).1⟩
  timing := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro rights base s e
    obtain ⟨t, run, _⟩ := execute e
    exact ⟨t, run, trace_bound base s⟩
  effects := by
    intro rights base s e
    obtain ⟨t, run, _, live, _⟩ := execute e
    exact ⟨t, run, live, (Retires.quiet run).1, (Retires.quiet run).2.2⟩

end Libp2p.GossipInReady.X86_64
