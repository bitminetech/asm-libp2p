import Proofs.GossipInReadyX86_64Finish
import Requirements.GossipInReadyX86_64Equal
import Proofs.PartialFlagsX86_64Call

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (readWord_disjoint)

set_option maxHeartbeats 2000000

theorem final_result (base : Addr) (s : Cpu) :
    (finalMemory base s).readSize .q (input s).inboundAddress = (input s).streamIndex ∧
    (finalMemory base s).readSize .q (input s).flagsAddress =
      resetNegotiation ((input s).read (input s).flagsAddress) := by
  rw [finalForm]
  refine ⟨?_, readSize_writeSize_q _ _ _⟩
  rw [readWord_disjoint _ _ _ _ (fun p inside other => separate s p other inside)]
  exact readSize_writeSize_q _ _ _

theorem trace_bound (base : Addr) (s : Cpu) : (fullTrace base s).length = 35 := by
  simp [fullTrace, streamTrace, peerTrace, StreamIndex.X86_64.path, PeerAt.X86_64.path]

theorem final_outside (base : Addr) (s : Cpu) (a : Addr)
    (away : ¬ Span (frame s) 48 a) (inbound : ¬ Span (input s).inboundAddress 8 a)
    (flags : ¬ Span (input s).flagsAddress 8 a) :
    (finalMemory base s).read a = s.mem.read a := by
  have word (i : Fin 6) : ¬ Span (slot s i.val) 8 a :=
    fun inside => away (subspan (offset := 8 * i.val) (size := 8) (by have := i.isLt; omega) inside)
  simp only [finalForm, recorded, peerMemory, peerSetupMemory, streamMemory, streamSetupMemory, savedMemory]
  rw [PartialFlags.X86_64.patchOutside _ _ _ _ flags,
    PartialFlags.X86_64.patchOutside _ _ _ _ inbound,
    PartialFlags.X86_64.patchOutside _ (slot s 5) _ _ (word 5),
    PartialFlags.X86_64.patchOutside _ (slot s 0) _ _ (word 0),
    PartialFlags.X86_64.patchOutside _ (slot s 4) _ _ (word 4),
    PartialFlags.X86_64.patchOutside _ (slot s 3) _ _ (word 3),
    PartialFlags.X86_64.patchOutside _ (slot s 0) _ _ (word 0),
    PartialFlags.X86_64.patchOutside _ (slot s 2) _ _ (word 2),
    PartialFlags.X86_64.patchOutside _ (slot s 1) _ _ (word 1)]

private theorem stack_data (s : Cpu) (j : Fin 6) (i : Fin 8) (write : Bool) :
    AllowedData s (slot s j.val + BitVec.ofNat 64 i.val) write :=
  .inl (subspan (offset := 8*j.val) (size := 8) (by have := j.isLt; omega) ⟨i.val,i.isLt,rfl⟩)

private theorem wrapper_data {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s)
    {j : Nat} {p : Addr} {n : Nat} {w : Bool} (access : (w,p,n) ∈ (wrapperAccess base s j).2)
    (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold wrapperAccess at access
  dsimp only at access
  split at access <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at access
  all_goals try (have both : _ ∨ _ := access; clear access; rcases both with access | access)
  all_goals cases access
  all_goals first
    | exact stack_data s 0 i _
    | exact stack_data s 1 i _
    | exact stack_data s 2 i _
    | exact stack_data s 3 i _
    | exact stack_data s 4 i _
    | exact stack_data s 5 i _
    | exact .inr (.inl ⟨i.val,i.isLt,rfl⟩)
    | exact .inr (.inr (.inl ⟨i.val,i.isLt,rfl⟩))
    | exact .inr (.inr (.inr ⟨rfl, .inr (.inr ⟨i.val,i.isLt,rfl⟩)⟩))
    | exact .inr (.inr (.inr ⟨rfl, .inr (.inl ⟨i.val,i.isLt,rfl⟩)⟩))
    | exact .inr (.inr (.inr ⟨rfl, .inl (subspan (streamPeerWithin e.layout) ⟨i.val,i.isLt,rfl⟩)⟩))

theorem all_data {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) {event : Event}
    (member : event ∈ fullTrace base s) {p : Addr} {n : Nat} {w : Bool}
    (access : (w,p,n) ∈ event.2) (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold fullTrace at member
  simp only [List.mem_append] at member
  rcases member with ((((prologue | stream) | bridge) | peer) | tail)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp prologue
    exact wrapper_data e access i
  · obtain ⟨o, _, rfl⟩ := List.mem_map.mp stream
    unfold StreamIndex.X86_64.eventAt at access
    dsimp only at access
    split at access <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at access <;>
      rcases access with ⟨rfl,rfl,rfl⟩
    · exact .inr (.inr (.inr ⟨rfl, .inr (.inl ⟨i.val,i.isLt,rfl⟩)⟩))
    · exact .inr (.inr (.inr ⟨rfl, .inl (subspan (offset := 1312) (size := 8)
        (Nat.le_trans (by decide) (headerBound e)) ⟨i.val,i.isLt,rfl⟩)⟩))
    · exact stack_data s 3 i true
    · exact stack_data s 0 i false
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp bridge
    exact wrapper_data e access i
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp peer
    unfold PeerAt.X86_64.eventAt at access
    dsimp only at access
    split at access <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at access <;>
      rcases access with ⟨rfl,rfl,rfl⟩
    · exact stack_data s 4 i false
    · exact .inr (.inr (.inr ⟨rfl, .inl (subspan (offset := 1328) (size := 8)
        (Nat.le_trans (by decide) (headerBound e)) ⟨i.val,i.isLt,rfl⟩)⟩))
    · exact stack_data s 5 i true
    · exact stack_data s 0 i false
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp tail
    exact wrapper_data e access i

end Libp2p.GossipInReady.X86_64
