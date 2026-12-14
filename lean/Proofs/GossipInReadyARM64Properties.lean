import Proofs.GossipInReadyARM64Serial
import Requirements.GossipInReadyARM64Equal

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree write64_outside)
open VarintLength.ARM64 (write8_allPerm)

private theorem separate_before (base : Addr) (left right delta : Nat)
    (apart : right ≤ delta) (fits : delta + left ≤ 2^64) :
    Disjoint base left (base - BitVec.ofNat 64 delta) right := by
  rintro a ⟨i, hi, h⟩ ⟨j, hj, k⟩
  have same := h.symm.trans k
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
  have cancel := (BitVec.add_right_inj base).mp same
  have moved := congrArg (fun a => BitVec.ofNat 64 delta + a) cancel
  dsimp only at moved
  rw [← BitVec.add_assoc, show BitVec.ofNat 64 delta + -BitVec.ofNat 64 delta = 0#64 by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self], BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  have di : delta + i < 2^64 := by omega
  have dj : j < 2^64 := by omega
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt di, Nat.mod_eq_of_lt dj] at n
  omega

private theorem wrapper_stream (base : Addr) : Disjoint base 96 (streamEntry base) 44 :=
  separate_before base 96 44 23760 (by decide) (by decide)

private theorem wrapper_peer (base : Addr) : Disjoint base 96 (peerEntry base) 28 :=
  separate_before base 96 28 9808 (by decide) (by decide)

private theorem stream_peer (base : Addr) : Disjoint (streamEntry base) 44 (peerEntry base) 28 := by
  have exactly : peerEntry base - BitVec.ofNat 64 13952 = streamEntry base := by
    unfold streamEntry peerEntry
    rw [BitVec.sub_sub]
    rfl
  rw [← exactly]
  intro a l r
  exact separate_before (peerEntry base) 28 44 13952 (by decide) (by decide) a r l

private theorem wrapper_in (base : Addr) (i : Fin 24) : Span base 96 (site base i.val) :=
  ⟨4 * i.val, by have := i.isLt; omega, rfl⟩

theorem Step.code {base : Addr} {s t : State} {event : Access} (step : Step base s t event) :
    Span base 96 event.1 ∨ Span (streamEntry base) 44 event.1 ∨ Span (peerEntry base) 28 event.1 := by
  cases step with
  | wrapper i _ pc _ _ =>
    apply Or.inl
    change Span base 96 s.pc
    rw [pc]
    exact wrapper_in base i
  | stream range _ => exact .inr (.inl range)
  | peer range _ => exact .inr (.inr range)

private theorem same_step {base : Addr} {s t u : State} {e f : Access}
    (a : Step base s t e) (b : Step base s u f) (same : e.1 = f.1) : t = u := by
  cases a with
  | wrapper i _ pc fetched _ =>
    have span : Span base 96 s.pc := pc ▸ wrapper_in base i
    cases b with
    | wrapper _ _ _ other _ =>
      rw [fetched] at other
      rw [Option.some.inj other]
    | stream inside _ => exact (wrapper_stream base _ (same ▸ span) inside).elim
    | peer inside _ => exact (wrapper_peer base _ (same ▸ span) inside).elim
  | stream range leaf =>
    cases b with
    | wrapper i _ pc _ _ =>
      have span : Span base 96 s.pc := pc ▸ wrapper_in base i
      exact (wrapper_stream base _ (same.symm ▸ span) range).elim
    | stream _ other =>
      cases leaf with
      | exec _ found _ _ =>
        cases other with
        | exec _ fetched _ _ =>
          rw [found] at fetched
          rw [Option.some.inj fetched]
    | peer inside _ => exact (stream_peer base _ (same ▸ range) inside).elim
  | peer range leaf =>
    cases b with
    | wrapper i _ pc _ _ =>
      have span : Span base 96 s.pc := pc ▸ wrapper_in base i
      exact (wrapper_peer base _ (same.symm ▸ span) range).elim
    | stream inside _ => exact (stream_peer base _ inside (same ▸ range)).elim
    | peer _ other =>
      cases leaf with
      | exec _ found _ _ =>
        cases other with
        | exec _ fetched _ _ =>
          rw [found] at fetched
          rw [Option.some.inj fetched]

theorem Retires.unique {base : Addr} {s t u : State} {events : List Access}
    (a : Retires base events s t) (b : Retires base events s u) : t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next left _ ih =>
    cases b with
    | next right tail =>
      cases same_step left right rfl
      exact ih tail

theorem Retires.code {base : Addr} {s t : State} {events : List Access}
    (r : Retires base events s t) {event : Access} (member : event ∈ events) :
    Span base 96 event.1 ∨ Span (streamEntry base) 44 event.1 ∨ Span (peerEntry base) 28 event.1 := by
  induction r with
  | done => exact (List.not_mem_nil member).elim
  | next first _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact first.code
    · exact ih later

theorem final_outside (s : State) (a : Addr)
    (frameOut : ¬ Span (frame s) 64 a) (inboundOut : ¬ Span (input s).inboundAddress 8 a)
    (flagsOut : ¬ Span (input s).flagsAddress 8 a) :
    (finalMemory s).cells a = s.mem.cells a := by
  change ((inboundMemory s).write64 (input s).flagsAddress _).cells a = _
  have disjoint : Disjoint a 1 (frame s) 64 := by
    rintro p ⟨i, hi, hp⟩ f
    have z : i = 0 := by omega
    subst i
    change p = a + 0#64 at hp
    rw [BitVec.add_zero] at hp
    exact frameOut (hp ▸ f)
  have same := frame_agree s 7 disjoint a ⟨0, by decide, by simp⟩
  rw [(frame_stage s).2.2.2] at same
  exact (write64_outside _ _ _ _ flagsOut).trans ((write64_outside _ _ _ _ inboundOut).trans same)

theorem final_permissions (s : State) (a : Addr) : (finalMemory s).perm a = s.mem.perm a := by
  have word (m : Memory) (p v : Addr) : (m.write64 p v).perm a = m.perm a := by
    simp only [Memory.write64, VarintLength.ARM64.write8_perm]
  unfold finalMemory Input.updates
  simp only [List.foldl_cons, List.foldl_nil, peerMemory, peerSetupMemory, streamMemory, savedMemory, word]

theorem final_result (s : State) :
    (finalMemory s).read64 (input s).inboundAddress = (input s).streamIndex ∧
    (finalMemory s).read64 (input s).flagsAddress = resetNegotiation ((input s).read (input s).flagsAddress) := by
  have same : Agree (finalMemory s) (inboundMemory s) (input s).inboundAddress 8 :=
    Agree.write64 (fun _ _ => rfl) (fun a b c => recordFields s a c b)
  exact ⟨same.read64.trans (VarintLength.ARM64.read64_after_write64 _ _ _),
    VarintLength.ARM64.read64_after_write64 _ _ _⟩

private theorem stackData (s : State) (j : StackWord) (i : Fin 8) (write : Bool) :
    AllowedData s (slot s j.val + BitVec.ofNat 64 i.val) write :=
  .inl (slotInFrame s j ⟨i.val, i.isLt, rfl⟩)

private theorem wrapper_data {base : Addr} {s : State} (e : Entry base s) {j : Nat}
    {p : Addr} {n : Nat} {w : Bool} (access : (p,n,w) ∈ (wrapperAccess base s j).2)
    (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold wrapperAccess at access
  dsimp only at access
  split at access
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stackData s 0 i true
    · exact stackData s 1 i true
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stackData s 2 i true
    · exact stackData s 3 i true
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stackData s 2 i false
    · exact stackData s 3 i false
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact .inr (.inr (.inr ⟨rfl, .inr ⟨i.val, i.isLt, rfl⟩⟩))
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact .inr (.inr (.inr ⟨rfl, .inl (subspan (streamPeerWithin e.layout) ⟨i.val, i.isLt, rfl⟩)⟩))
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact stackData s 5 i true
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact stackData s 2 i false
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact stackData s 4 i false
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact stackData s 6 i false
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact .inr (.inl ⟨i.val, i.isLt, rfl⟩)
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact .inr (.inr (.inl ⟨i.val, i.isLt, rfl⟩))
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact .inr (.inr (.inl ⟨i.val, i.isLt, rfl⟩))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stackData s 0 i false
    · exact stackData s 1 i false
  · exact (List.not_mem_nil access).elim

private theorem stream_data {base : Addr} {s : State} (e : Entry base s) {j : Nat}
    {p : Addr} {n : Nat} {w : Bool}
    (access : (p,n,w) ∈ (streamAccess (streamEntry base)
      (StreamIndex.ARM64.eventAt (streamEntry base) (queryAddr s)
        (address (stateAddr s) StreamIndex.streamOffsetField) (slot s 4) j)).2)
    (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold streamAccess StreamIndex.ARM64.eventAt at access
  dsimp only at access
  split at access
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,h⟩
    have bit : ((streamEntry base + BitVec.ofNat 64 (4 * 0)) == streamEntry base + 32) = false := by
      apply beq_eq_false_iff_ne.mpr
      exact fun eq => (by decide : (0#64 : Addr) ≠ 32#64) ((BitVec.add_right_inj _).mp eq)
    rw [bit] at h
    subst w
    exact .inr (.inr (.inr ⟨rfl, .inr ⟨i.val, i.isLt, rfl⟩⟩))
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,h⟩
    have bit : ((streamEntry base + BitVec.ofNat 64 (4 * 1)) == streamEntry base + 32) = false := by
      apply beq_eq_false_iff_ne.mpr
      exact fun eq => (by decide : (4#64 : Addr) ≠ 32#64) ((BitVec.add_right_inj _).mp eq)
    rw [bit] at h
    subst w
    have after := e.layout.streams.offsetAfterHeader
    have fits := e.layout.streams.tableFits
    have hdr : 2008 ≤ (input s).bytes := by change 2008 ≤ _ at after; omega
    exact .inr (.inr (.inr ⟨rfl, .inl (subspan (offset := StreamIndex.streamOffsetField) (size := 8)
      (Nat.le_trans (by decide) hdr) ⟨i.val,i.isLt,rfl⟩)⟩))
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,h⟩
    exact stackData s 4 i w
  · exact (List.not_mem_nil access).elim

private theorem peer_data {base : Addr} {s : State} (e : Entry base s) {j : Nat}
    {p : Addr} {n : Nat} {w : Bool}
    (access : (p,n,w) ∈ (peerAccess (peerEntry base)
      (PeerAt.ARM64.eventAt (peerEntry base) (slot s 5)
        (address (stateAddr s) PeerAt.peerOffsetField) (slot s 6) j)).2)
    (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold peerAccess PeerAt.ARM64.eventAt at access
  dsimp only at access
  split at access
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,h⟩
    exact stackData s 5 i w
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,h⟩
    have bit : ((peerEntry base + BitVec.ofNat 64 (4 * 1)) == peerEntry base + 16) = false := by
      apply beq_eq_false_iff_ne.mpr
      exact fun eq => (by decide : (4#64 : Addr) ≠ 16#64) ((BitVec.add_right_inj _).mp eq)
    rw [bit] at h
    subst w
    have after := e.layout.streams.offsetAfterHeader
    have fits := e.layout.streams.tableFits
    have hdr : 2008 ≤ (input s).bytes := by change 2008 ≤ _ at after; omega
    exact .inr (.inr (.inr ⟨rfl, .inl (subspan (offset := PeerAt.peerOffsetField) (size := 8)
      (Nat.le_trans (by decide) hdr) ⟨i.val,i.isLt,rfl⟩)⟩))
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,h⟩
    exact stackData s 6 i w
  · exact (List.not_mem_nil access).elim
theorem all_data {base : Addr} {s : State} (e : Entry base s) {event : Access}
    (member : event ∈ fullTrace base s) {p : Addr} {n : Nat} {w : Bool}
    (access : (p,n,w) ∈ event.2) (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold fullTrace at member
  simp only [List.mem_append] at member
  rcases member with ((((prologue | stream) | bridge) | peer) | tail)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp prologue
    exact wrapper_data e access i
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp stream
    exact stream_data e access i
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp bridge
    exact wrapper_data e access i
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp peer
    exact peer_data e access i
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp tail
    exact wrapper_data e access i

theorem trace_bound (base : Addr) (s : State) : (fullTrace base s).length ≤ 42 := by
  change 42 ≤ 42
  decide

end Libp2p.GossipInReady.ARM64
