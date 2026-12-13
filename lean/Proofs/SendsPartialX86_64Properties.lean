import Proofs.SendsPartialX86_64Serial

namespace Libp2p.SendsPartial.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000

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

private theorem wrapper_flags (base : Addr) :
    Disjoint base image.length (flagsEntry base) PartialFlags.X86_64.image.length :=
  separate_before base _ _ 208 (by decide) (by decide)

private theorem wrapper_topic (base : Addr) :
    Disjoint base image.length (topicEntry base) TopicAt.X86_64.image.length :=
  separate_before base _ _ 23040 (by decide) (by decide)

private theorem flags_topic (base : Addr) :
    Disjoint (flagsEntry base) PartialFlags.X86_64.image.length
      (topicEntry base) TopicAt.X86_64.image.length := by
  have address : flagsEntry base - BitVec.ofNat 64 22800 = topicEntry base := by
    unfold flagsEntry topicEntry
    rw [BitVec.sub_sub]
    rfl
  rw [← address]
  exact separate_before _ _ _ 22800 (by decide) (by decide)

private theorem wrapper_in (base : Addr) (i : Fin 24) : Span base image.length (site base i.val) :=
  ⟨offsets[i.val]!, (show ∀ k : Fin 24, offsets[k.val]! < image.length by decide +kernel) i, rfl⟩

theorem Step.code {rights : Rights} {base : Addr} {s t : Cpu} {event : Event}
    (run : Step rights base s t event) :
    Span base image.length event.1 ∨
    Span (flagsEntry base) PartialFlags.X86_64.image.length event.1 ∨
    Span (topicEntry base) TopicAt.X86_64.image.length event.1 := by
  cases run with
  | wrapper i _ pc _ _ _ =>
    apply Or.inl
    have observed : ∀ inst, (observation s inst).1 = s.rip := by
      intro ⟨op,len⟩
      cases op <;> try rfl
      rename_i target
      cases target <;> rfl
    rw [observed, pc]
    exact wrapper_in _ i
  | flags i _ span _ _ _ => exact .inr (.inl span)
  | topic span _ _ _ => exact .inr (.inr span)

private theorem topic_pc {base : Addr} {s t : Cpu} {e : Event}
    (run : TopicAt.X86_64.ObservedStep base s t e) : e.1 = s.rip := by
  cases run
  rfl

private theorem same_step {rights : Rights} {base : Addr} {s t u : Cpu} {e f : Event}
    (one : Step rights base s t e) (two : Step rights base s u f) : t = u := by
  cases one with
  | wrapper i live pc fetch _ _ =>
    cases two with
    | wrapper j _ _ fetch' _ _ => rw [Option.some.inj (fetch.symm.trans fetch')]
    | flags _ _ inside _ _ _ => exact False.elim (wrapper_flags base _ (pc.symm ▸ wrapper_in base i) inside)
    | topic inside _ _ run =>
      exact False.elim (wrapper_topic base _ (pc.symm ▸ wrapper_in base i) (topic_pc run ▸ inside))
  | flags i live inside fetch _ _ =>
    cases two with
    | wrapper j _ pc _ _ _ => exact False.elim (wrapper_flags base _ (pc.symm ▸ wrapper_in base j) inside)
    | flags j _ _ fetch' _ _ => rw [Option.some.inj (fetch.symm.trans fetch')]
    | topic there _ _ run => exact False.elim (flags_topic base _ inside (topic_pc run ▸ there))
  | topic inside _ _ run =>
    cases two with
    | wrapper j _ pc _ _ _ =>
      exact False.elim (wrapper_topic base _ (pc.symm ▸ wrapper_in base j) (topic_pc run ▸ inside))
    | flags j _ there _ _ _ => exact False.elim (flags_topic base _ there (topic_pc run ▸ inside))
    | topic _ _ _ run' =>
      cases run with
      | exec i _ fetched =>
        cases run' with
        | exec j _ fetched' => rw [Option.some.inj (fetched.symm.trans fetched')]

theorem Retires.unique {rights : Rights} {base : Addr} {s t u : Cpu} {events : List Event}
    (r : Retires rights base events s t) (q : Retires rights base events s u) : t = u := by
  induction r generalizing u with
  | done => cases q; rfl
  | next first rest ih =>
    cases q with
    | next other later =>
      have same := same_step first other
      cases same
      exact ih later

theorem Retires.code {rights : Rights} {base : Addr} {s t : Cpu} {events : List Event}
    (r : Retires rights base events s t) {e : Event} (member : e ∈ events) :
    Span base image.length e.1 ∨ Span (flagsEntry base) PartialFlags.X86_64.image.length e.1 ∨
      Span (topicEntry base) TopicAt.X86_64.image.length e.1 := by
  induction r with
  | done => exact (List.not_mem_nil member).elim
  | next head _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    · exact head.code
    · exact ih h

theorem final_result (base : Addr) (s : Cpu) :
    (finalMemory base s).readSize .q (outputAddr s) = (input s).outcome :=
  readSize_writeSize_q _ _ _

theorem trace_bound (base : Addr) (s : Cpu) : (fullTrace base s).length ≤ 48 := by
  simp only [fullTrace, PartialFlags.X86_64.trace, List.length_append, List.length_map,
    List.length_range, TopicAt.X86_64.path]
  unfold PartialFlags.X86_64.path
  split <;> (try split) <;> decide +kernel


theorem final_outside (base : Addr) (s : Cpu) (a : Addr)
    (away : ¬ Span (frame s) 48 a) (output : ¬ Span (outputAddr s) 8 a) :
    (finalMemory base s).read a = s.mem.read a := by
  have word (i : Fin 6) : ¬ Span (slot s i.val) 8 a :=
    fun inside => away (subspan (offset := 8 * i.val) (size := 8) (by have := i.isLt; omega) inside)
  unfold finalMemory savedMemory
  dsimp only
  rw [PartialFlags.X86_64.patchOutside _ _ _ _ output,
    PartialFlags.X86_64.patchOutside _ (slot s 5) _ _ (word 5),
    PartialFlags.X86_64.patchOutside _ (slot s 0) _ _ (word 0),
    PartialFlags.X86_64.patchOutside _ (slot s 4) _ _ (word 4),
    PartialFlags.X86_64.patchOutside _ (slot s 0) _ _ (word 0),
    PartialFlags.X86_64.patchOutside _ (slot s 3) _ _ (word 3),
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
  split at access <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at access <;>
    rcases access with ⟨rfl,rfl,rfl⟩
  all_goals first
    | exact stack_data s 0 i _
    | exact stack_data s 1 i _
    | exact stack_data s 2 i _
    | exact stack_data s 3 i _
    | exact stack_data s 4 i _
    | exact stack_data s 5 i _
    | exact .inr (.inl ⟨i.val,i.isLt,rfl⟩)
    | exact .inr (.inr ⟨rfl, .inr (.inr ⟨i.val,i.isLt,rfl⟩)⟩)
    | exact .inr (.inr ⟨rfl, .inl (subspan (flagsWithinTopic e.layout) ⟨i.val,i.isLt,rfl⟩)⟩)

private theorem flags_data {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s)
    {o : VarintPut.X86_64.Observation}
    (member : o ∈ PartialFlags.X86_64.trace (flagsEntry base) (slot s 0) (flagsInput s))
    {p : Addr} {n : Nat} {w : Bool} (access : (w,p,n) ∈ (flagsAccess o).2) (i : Fin n) :
    AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  obtain ⟨t, _, ready⟩ := startsFlags e
  obtain ⟨_, _, _, accesses⟩ := PartialFlags.X86_64.equal.memorySafety _ _ _ _ (flagsBoundary e ready)
  rw [← flagsTrace e ready] at member
  have covered := accesses o member
  simp only [flagsAccess, List.mem_append] at access
  rcases access with reads | writes
  · obtain ⟨⟨a,k⟩, seen, h⟩ := List.mem_map.mp reads
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    have found : o.read = some (a,k) := by simpa using seen
    have bound := covered.1 a k found i.val i.isLt
    unfold PartialFlags.X86_64.readable at bound
    rw [ready.state, ready.query, ready.sp] at bound
    rcases bound with st | query | slot
    · exact .inr (.inr ⟨rfl,.inl st⟩)
    · exact .inr (.inr ⟨rfl,.inr (.inl query)⟩)
    · exact .inl (subspan (offset := 0) (size := 8) (by decide) slot)
  · obtain ⟨⟨a,k⟩, seen, h⟩ := List.mem_map.mp writes
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    have found : o.write = some (a,k) := by simpa using seen
    have bound := covered.2 a k found i.val i.isLt
    rw [ready.output] at bound
    exact .inl (subspan (offset := 32) (size := 8) (by decide) bound)

private theorem topic_data {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s)
    {j : Nat} {p : Addr} {n : Nat} {w : Bool}
    (access : (w,p,n) ∈ (TopicAt.X86_64.eventAt (topicEntry base) (topicIndexAddr s)
      (PartialFlags.offset (stateAddr s) TopicAt.topicOffsetField) (slot s 5) (slot s 0) j).2)
    (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
  unfold TopicAt.X86_64.eventAt at access
  dsimp only at access
  split at access <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at access <;>
    rcases access with ⟨rfl,rfl,rfl⟩
  · exact .inr (.inr ⟨rfl, .inr (.inl (subspan (offset := 8) (size := 8) (by decide)
      ⟨i.val,i.isLt,rfl⟩))⟩)
  · have hdr : 2008 ≤ (input s).bytes := e.layout.topicHeader
    exact .inr (.inr ⟨rfl, .inl (subspan (offset := TopicAt.topicOffsetField) (size := 8)
      (Nat.le_trans (by decide) hdr) ⟨i.val,i.isLt,rfl⟩)⟩)
  · exact stack_data s 5 i true
  · exact stack_data s 0 i false

theorem all_data {rights : Rights} {base : Addr} {s : Cpu} (e : Entry rights base s) {event : Event}
    (member : event ∈ fullTrace base s) {p : Addr} {n : Nat} {w : Bool}
    (access : (w,p,n) ∈ event.2) (i : Fin n) : AllowedData s (p + BitVec.ofNat 64 i.val) w := by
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

end Libp2p.SendsPartial.X86_64
