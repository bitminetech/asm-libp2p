import Proofs.GossipInReadyARM64Concurrency
import Proofs.GossipInReadyARM64Properties

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span subspan)
open VarintLength.ARM64 (applyStateWrites patchState)

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem instruction_bytes {base : Addr} {s : State} {event : Access}
    (member : event ∈ fullTrace base s) {a : Addr} (inside : Span event.1 4 a) :
    Span base 96 a ∨ Span (streamEntry base) 44 a ∨ Span (peerEntry base) 28 a := by
  unfold fullTrace at member
  simp only [List.mem_append] at member
  rcases member with ((((prologue | flags) | bridge) | topic) | tail)
  · obtain ⟨j, bound, rfl⟩ := List.mem_map.mp prologue
    have hi := List.mem_range.mp bound
    exact .inl (subspan (offset := 4*j) (by omega) inside)
  · obtain ⟨j, path, rfl⟩ := List.mem_map.mp flags
    have bound : j < 11 := by simp [StreamIndex.ARM64.path] at path; omega
    exact .inr (.inl (subspan (offset := 4*j) (by omega) inside))
  · obtain ⟨j, path, rfl⟩ := List.mem_map.mp bridge
    have bound : j < 8 := List.mem_range.mp path
    exact .inl (subspan (offset := 4*(j+5)) (by omega) inside)
  · obtain ⟨j, path, rfl⟩ := List.mem_map.mp topic
    have bound : j < 7 := by simp [PeerAt.ARM64.path] at path; omega
    exact .inr (.inr (subspan (offset := 4*j) (by omega) inside))
  · obtain ⟨j, path, rfl⟩ := List.mem_map.mp tail
    have bound := List.mem_range.mp path
    exact .inl (subspan (offset := 4*(j+13)) (by omega) inside)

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
    rcases cover with frame | inbound | flags | ⟨_, state | query⟩
    · exact away (.inr (.inr (.inr (.inr (.inl frame)))))
    · exact away (.inr (.inr (.inr (.inr (.inr (.inl (inboundSlice entry _ inbound)))))))
    · exact away (.inr (.inr (.inr (.inr (.inr (.inl (flagsSlice entry _ flags)))))))
    · exact away (.inr (.inr (.inr (.inr (.inr (.inl state))))))
    · exact away (.inr (.inr (.inr (.inr (.inr (.inr query))))))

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


private theorem trace_agrees (base : Addr) (s t : State) (shared : PublicAgreement s t) :
    fullTrace base s = fullTrace base t := by
  obtain ⟨state, query, stack, stream, peer⟩ := shared
  have slots (i : Nat) : slot s i = slot t i := by unfold slot frame; rw [stack]
  have inbound : (input s).inboundAddress = (input t).inboundAddress := by
    change address (stateAddr s) ((input s).peerOffset + peerInboundField) =
      address (stateAddr t) ((input t).peerOffset + peerInboundField)
    rw [state, peer]
  have flags : (input s).flagsAddress = (input t).flagsAddress := by
    change address (stateAddr s) ((input s).peerOffset + peerFlagsField) =
      address (stateAddr t) ((input t).peerOffset + peerFlagsField)
    rw [state, peer]
  have wrappers : wrapperAccess base s = wrapperAccess base t := by
    funext i
    unfold wrapperAccess
    split <;> simp [slots, query, stream, state, inbound, flags]
  simp only [fullTrace, streamTrace, peerTrace, query, state, slots, wrappers]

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
      fun a f i o => memory ▸ final_outside s a f i o, fun a => memory ▸ final_permissions s a⟩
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
    intro a changed
    apply peer_leaves_byte
    intro w seen hit
    have overlap : Span (stateAddr s) (input s).bytes w.1 := by
      rcases changed with inbound | flags
      · exact hit ▸ inboundSlice entry _ inbound
      · exact hit ▸ flagsSlice entry _ flags
    exact (allowed w seen).2 (.inr (.inr (.inr (.inr (.inr (.inl overlap))))))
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

end Libp2p.GossipInReady.ARM64
