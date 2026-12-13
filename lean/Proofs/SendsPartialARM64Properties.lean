import Proofs.SendsPartialARM64Serial

namespace Libp2p.SendsPartial.ARM64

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

private theorem wrapper_flags (base : Addr) : Disjoint base 84 (flagsEntry base) 96 :=
  separate_before base 84 96 192 (by decide) (by decide)

private theorem wrapper_topic (base : Addr) : Disjoint base 84 (topicEntry base) 28 :=
  separate_before base 84 28 21920 (by decide) (by decide)

private theorem flags_topic (base : Addr) : Disjoint (flagsEntry base) 96 (topicEntry base) 28 := by
  have exactly : flagsEntry base - BitVec.ofNat 64 21728 = topicEntry base := by
    unfold flagsEntry topicEntry
    rw [BitVec.sub_sub]
    rfl
  rw [← exactly]
  exact separate_before (flagsEntry base) 96 28 21728 (by decide) (by decide)

private theorem wrapper_in (base : Addr) (i : Fin 21) : Span base 84 (site base i.val) :=
  ⟨4 * i.val, by have := i.isLt; omega, rfl⟩

theorem Step.code {base : Addr} {s t : State} {event : Access} (step : Step base s t event) :
    Span base 84 event.1 ∨ Span (flagsEntry base) 96 event.1 ∨ Span (topicEntry base) 28 event.1 := by
  cases step with
  | wrapper i _ pc _ _ =>
    apply Or.inl
    change Span base 84 s.pc
    rw [pc]
    exact wrapper_in base i
  | flags range _ => exact .inr (.inl range)
  | topic range _ => exact .inr (.inr range)

private theorem same_step {base : Addr} {s t u : State} {e f : Access}
    (a : Step base s t e) (b : Step base s u f) (same : e.1 = f.1) : t = u := by
  cases a with
  | wrapper i _ pc fetched _ =>
    have span : Span base 84 s.pc := pc ▸ wrapper_in base i
    cases b with
    | wrapper _ _ _ other _ =>
      rw [fetched] at other
      rw [Option.some.inj other]
    | flags inside _ => exact (wrapper_flags base _ (same ▸ span) inside).elim
    | topic inside _ => exact (wrapper_topic base _ (same ▸ span) inside).elim
  | flags range leaf =>
    cases b with
    | wrapper i _ pc _ _ =>
      have span : Span base 84 s.pc := pc ▸ wrapper_in base i
      exact (wrapper_flags base _ (same.symm ▸ span) range).elim
    | flags _ other =>
      cases leaf with
      | retire _ _ found _ =>
        cases other with
        | retire _ _ fetched _ =>
          rw [found] at fetched
          rw [Option.some.inj fetched]
    | topic inside _ => exact (flags_topic base _ (same ▸ range) inside).elim
  | topic range leaf =>
    cases b with
    | wrapper i _ pc _ _ =>
      have span : Span base 84 s.pc := pc ▸ wrapper_in base i
      exact (wrapper_topic base _ (same.symm ▸ span) range).elim
    | flags inside _ => exact (flags_topic base _ inside (same ▸ range)).elim
    | topic _ other =>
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
    Span base 84 event.1 ∨ Span (flagsEntry base) 96 event.1 ∨ Span (topicEntry base) 28 event.1 := by
  induction r with
  | done => exact (List.not_mem_nil member).elim
  | next first _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact first.code
    · exact ih later

theorem final_outside (s : State) (a : Addr)
    (frameOut : ¬ Span (frame s) 64 a) (out : ¬ Span (outputAddr s) 8 a) :
    (finalMemory s).cells a = s.mem.cells a := by
  change ((topicMemory s).write64 (outputAddr s) (input s).outcome).cells a = _
  have disjoint : Disjoint a 1 (frame s) 64 := by
    rintro p ⟨i, hi, hp⟩ frame
    have z : i = 0 := by omega
    subst i
    change p = a + 0#64 at hp
    rw [BitVec.add_zero] at hp
    exact frameOut (hp ▸ frame)
  exact (write64_outside _ _ _ _ out).trans
    (topicMem_agree s disjoint a ⟨0, by decide, by simp⟩)

theorem final_permissions (s : State) (a : Addr) :
    (finalMemory s).perm a = s.mem.perm a := by
  have word (m : Memory) (p v : Addr) : (m.write64 p v).perm a = m.perm a := by
    simp only [Memory.write64, VarintLength.ARM64.write8_perm]
  simp only [finalMemory, savedMemory, word]

theorem final_result (s : State) : (finalMemory s).read64 (outputAddr s) = (input s).outcome :=
  VarintLength.ARM64.read64_after_write64 _ _ _

private theorem stack_data (s : State) (j : StackWord) (i : Fin 8) (write : Bool) :
    AllowedData s (slot s j.val + BitVec.ofNat 64 i.val) write :=
  .inl (subspan (offset := 8 * j.val) (size := 8) (by have := j.isLt; omega) ⟨i.val, i.isLt, rfl⟩)

private theorem wrapper_data {base : Addr} {s : State} (e : Entry base s) {j : Nat}
    {p : Addr} {n : Nat} {w : Bool} (access : (p,n,w) ∈ (wrapperAccess base s j).2)
    (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold wrapperAccess at access
  dsimp only at access
  split at access
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stack_data s 0 i true
    · exact stack_data s 1 i true
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stack_data s 2 i true
    · exact stack_data s 3 i true
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact stack_data s 4 i true
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stack_data s 2 i false
    · exact stack_data s 3 i false
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact stack_data s 2 i false
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stack_data s 5 i false
    · exact stack_data s 6 i false
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact .inr (.inr ⟨rfl, .inl (subspan (flagsWithinTopic e.layout) ⟨i.val, i.isLt, rfl⟩)⟩)
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact stack_data s 4 i false
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩
    exact .inr (.inl ⟨i.val, i.isLt, rfl⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stack_data s 0 i false
    · exact stack_data s 1 i false
  · exact (List.not_mem_nil access).elim

private theorem flags_write {base : Addr} {s : State} {o : PartialFlags.ARM64.Observation}
    (member : o ∈ PartialFlags.ARM64.trace base (flagsInput s))
    {p : Addr} {n : Nat} (store : .write p n ∈ o.2) : p = slot s 5 ∧ n = 8 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
  unfold PartialFlags.ARM64.projected at store
  dsimp only at store
  split at store <;> simp [flagsInput] at store ⊢
  exact store

private theorem flags_data {base : Addr} {s : State} (e : Entry base s)
    {o : PartialFlags.ARM64.Observation} (member : o ∈ PartialFlags.ARM64.trace (flagsEntry base) (flagsInput s))
    {p : Addr} {n : Nat} {w : Bool} (access : (p,n,w) ∈ (flagsAccess o).2) (i : Fin n) :
    AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  obtain ⟨m, seen, eq⟩ := List.mem_map.mp access
  cases m with
  | read a size =>
    change (a, size, false) = (p,n,w) at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    obtain ⟨_, _, _, _, reads⟩ := PartialFlags.ARM64.equal.memorySafety _ _ _ (flagsBoundary e)
    rw [← flagsTrace e] at member
    have bound := reads o member a size seen i
    have sr : (flagsReady base s).readReg64 .x0 = stateAddr s := rfl
    have qr : (flagsReady base s).readReg64 x1 = queryAddr s := rfl
    rw [sr, qr] at bound
    refine .inr (.inr ⟨rfl, ?_⟩)
    rcases bound with ⟨j,h⟩ | ⟨j,h⟩
    · exact .inl ⟨j.val,j.isLt,h⟩
    · exact .inr ⟨j.val,j.isLt,h⟩
  | write a size =>
    change (a, size, true) = (p,n,w) at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    obtain ⟨rfl,rfl⟩ := flags_write member seen
    exact stack_data s 5 i true

private theorem topic_data {base : Addr} {s : State} (e : Entry base s) {j : Nat}
    {p : Addr} {n : Nat} {w : Bool}
    (access : (p,n,w) ∈ (topicAccess (topicEntry base)
      (TopicAt.ARM64.eventAt (topicEntry base) (topicIndexAddr s)
        (PartialFlags.offset (stateAddr s) TopicAt.topicOffsetField) (slot s 6) j)).2)
    (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold topicAccess TopicAt.ARM64.eventAt at access
  dsimp only at access
  split at access
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,h⟩
    have bit : ((topicEntry base + BitVec.ofNat 64 (4 * 0)) == topicEntry base + 16) = false := by
      apply beq_eq_false_iff_ne.mpr
      exact fun eq => (by decide : (0#64 : Addr) ≠ 16#64) ((BitVec.add_right_inj _).mp eq)
    rw [bit] at h
    subst w
    exact .inr (.inr ⟨rfl, .inr (subspan (offset := 8) (size := 8) (by decide) ⟨i.val,i.isLt,rfl⟩)⟩)
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,h⟩
    have bit : ((topicEntry base + BitVec.ofNat 64 (4 * 1)) == topicEntry base + 16) = false := by
      apply beq_eq_false_iff_ne.mpr
      exact fun eq => (by decide : (4#64 : Addr) ≠ 16#64) ((BitVec.add_right_inj _).mp eq)
    rw [bit] at h
    subst w
    have hdr : 2008 ≤ (input s).bytes := e.layout.topicHeader
    exact .inr (.inr ⟨rfl, .inl (subspan (offset := TopicAt.topicOffsetField) (size := 8)
      (Nat.le_trans (by decide) hdr) ⟨i.val,i.isLt,rfl⟩)⟩)
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at access
    rcases access with ⟨rfl,rfl,h⟩
    exact stack_data s 6 i w
  · exact (List.not_mem_nil access).elim

theorem all_data {base : Addr} {s : State} (e : Entry base s) {event : Access}
    (member : event ∈ fullTrace base s) {p : Addr} {n : Nat} {w : Bool}
    (access : (p,n,w) ∈ event.2) (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold fullTrace at member
  simp only [List.mem_append] at member
  rcases member with ((((prologue | flags) | bridge) | topic) | tail)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp prologue
    exact wrapper_data e access i
  · obtain ⟨o, seen, rfl⟩ := List.mem_map.mp flags
    exact flags_data e seen access i
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp bridge
    exact wrapper_data e access i
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp topic
    exact topic_data e access i
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp tail
    exact wrapper_data e access i

theorem trace_bound (base : Addr) (s : State) : (fullTrace base s).length ≤ 51 := by
  simp only [fullTrace, List.length_append, List.length_map, List.length_range,
    TopicAt.ARM64.path, PartialFlags.ARM64.trace, PartialFlags.ARM64.path]
  split
  · decide
  · split <;> decide

end Libp2p.SendsPartial.ARM64
