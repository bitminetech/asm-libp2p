import Proofs.OnSentARM64Concurrency
import Proofs.SlotReference

namespace Libp2p.OnSent.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

private theorem caller_location {base : Word} {s t : State} {e : Access}
    (step : Step base s t e) :
    Span base 84 e.1 ∨ Span (conn base) 52 e.1 ∨ Span (Conn.ARM64.leaf (conn base)) 76 e.1 := by
  cases step with
  | caller i _ pc _ _ => exact .inl ⟨4*i.val, by have := i.isLt; omega, pc⟩
  | callee step =>
    have run := Conn.ARM64.Retires.next step (.done _)
    exact .inr (Conn.ARM64.retire_pc run List.mem_cons_self)

theorem Retires.location {base : Word} {s t : State} {events : List Access}
    (run : Retires base events s t) {e : Access} (member : e ∈ events) :
    Span base 84 e.1 ∨ Span (conn base) 52 e.1 ∨ Span (Conn.ARM64.leaf (conn base)) 76 e.1 := by
  induction run with
  | done => exact (List.not_mem_nil member).elim
  | next step _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact caller_location step
    · exact ih tail

private theorem same_step {base : Word} {s t u : State} {event other : Access}
    (wrapperLookup : Disjoint base 84 (conn base) 52)
    (wrapperSlot : Disjoint base 84 (Conn.ARM64.leaf (conn base)) 76)
    (codeSeparate : Disjoint (conn base) 52 (Conn.ARM64.leaf (conn base)) 76)
    (first : Step base s t event) (second : Step base s u other)
    (same : event.1 = other.1) : t = u := by
  cases first with
  | caller i _ pc loaded _ =>
    cases second with
    | caller j _ _ other _ =>
      rw [loaded] at other
      rw [Option.some.inj other]
    | callee second =>
      obtain span | span := Conn.ARM64.retire_pc (.next second (.done _)) List.mem_cons_self
      · exact (wrapperLookup _ (same ▸ (show Span base 84 s.pc from
          ⟨4*i.val, by have := i.isLt; omega, pc⟩)) span).elim
      · exact (wrapperSlot _ (same ▸ (show Span base 84 s.pc from
          ⟨4*i.val, by have := i.isLt; omega, pc⟩)) span).elim
  | callee first =>
    cases second with
    | caller i _ pc _ _ =>
      obtain span | span := Conn.ARM64.retire_pc (.next first (.done _)) List.mem_cons_self
      · exact (wrapperLookup _ (same.symm ▸ (show Span base 84 s.pc from
          ⟨4*i.val, by have := i.isLt; omega, pc⟩)) span).elim
      · exact (wrapperSlot _ (same.symm ▸ (show Span base 84 s.pc from
          ⟨4*i.val, by have := i.isLt; omega, pc⟩)) span).elim
    | callee second => exact Conn.ARM64.same_step codeSeparate first second same

theorem Retires.deterministic {base : Word} {s t u : State} {events : List Access}
    (wrapperLookup : Disjoint base 84 (conn base) 52)
    (wrapperSlot : Disjoint base 84 (Conn.ARM64.leaf (conn base)) 76)
    (codeSeparate : Disjoint (conn base) 52 (Conn.ARM64.leaf (conn base)) 76)
    (first : Retires base events s t) (second : Retires base events s u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | next step _ ih =>
    cases second with
    | next other trail =>
      have same := same_step wrapperLookup wrapperSlot codeSeparate step other rfl
      cases same
      exact ih trail

theorem final_outside {base : Word} {s : State} {g : Conn.Geometry} {p : Word}
    (stack : ¬ Span (s.sp - 96) 96 p) (write : ¬ Changes s g p) :
    (finalMemory base s g).cells p = s.mem.cells p := by
  have apart : Disjoint p 1 (s.sp - 96) 96 := by
    rintro a ⟨i, hi, rfl⟩ member
    have zero : i = 0 := by omega
    subst i
    exact stack (by simpa using member)
  have frozen := (memory_agree (base := base) (g := g) apart) p
    ⟨0, by decide, by simp⟩
  unfold finalMemory
  cases found : reference (request s g) (wordsAt s) with
  | none => exact frozen
  | some update =>
    rw [MplexHeader.ARM64.Memory.write64_outside]
    · exact frozen
    · exact fun inner => write ⟨update, found, inner⟩

theorem final_perm {base : Word} {s : State} {g : Conn.Geometry} (p : Word) :
    (finalMemory base s g).perm p = s.mem.perm p := by
  unfold finalMemory
  split
  · exact lookup_perm p
  · simp only [Memory.write64, VarintLength.ARM64.write8_perm, lookup_perm]

private theorem stack_authorized {s : State} {extent : Nat} {g : Conn.Geometry}
    {k : Nat} (fits : 8*(6+k)+8 ≤ 96) {p : Word} (inside : Span (stackWord s k) 8 p) (w : Bool) :
    Authorized s extent g p w := by
  left
  rw [stackWord_address] at inside
  exact subspan fits inside

private theorem setup_access {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    {event : Access} (member : event ∈ setupTrace base s)
    {p n w} (access : (p,n,w) ∈ event.2) (i : Fin n) :
    Authorized s extent g (p + BitVec.ofNat 64 i.val) w := by
  obtain ⟨j, valid, rfl⟩ := List.mem_map.mp member
  have jBound := List.mem_range.mp valid
  have jValues : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases jValues with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
  · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stack_authorized (k := 0) (by decide) ⟨i.val,i.isLt,rfl⟩ true
    · exact stack_authorized (k := 1) (by decide) ⟨i.val,i.isLt,rfl⟩ true
  · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact stack_authorized (k := 2) (by decide) ⟨i.val,i.isLt,rfl⟩ true
    · exact stack_authorized (k := 3) (by decide) ⟨i.val,i.isLt,rfl⟩ true

private theorem nested_access {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) {event : Access}
    (member : event ∈ Conn.ARM64.fullTrace (conn base) (calleeEntryState base s) g)
    {p n w} (access : (p,n,w) ∈ event.2) (i : Fin n) :
    Authorized s extent g (p + BitVec.ofNat 64 i.val) w := by
  have footprint := Conn.ARM64.footprint (checked_entry e) member access
  rcases footprint with ⟨rfl, k, rfl⟩ | ⟨rfl, casesW⟩
  · left
    change Span (s.sp - 96) 96
      (Conn.ARM64.frame (calleeEntryState base s) + BitVec.ofNat 64 (8*k.val) + BitVec.ofNat 64 i.val)
    rw [lookupFrame]
    exact subspan (offset := 8*k.val) (show 8*k.val+8 ≤ 96 by have := k.isLt; omega) ⟨i.val,i.isLt,rfl⟩
  · cases w
    · rcases casesW with atInput | ⟨off, h, _, rfl⟩
      · right
        apply Or.inr
        rw [atInput]
        exact subspan (offset := 16) (size := 8) (by decide) ⟨i.val,i.isLt,rfl⟩
      · right
        exact .inl (subspan h ⟨i.val,i.isLt,rfl⟩)
    · left
      rw [casesW]
      exact out_in_frame s ⟨i.val,i.isLt,rfl⟩

private theorem return_access {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) {event : Access} (member : event ∈ returnTrace base s g)
    {p n w} (access : (p,n,w) ∈ event.2) (i : Fin n) :
    Authorized s extent g (p + BitVec.ofNat 64 i.val) w := by
  unfold returnTrace at member
  cases changeAt : reference (request s g) (wordsAt s) with
  | none =>
    simp only [changeAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    · obtain ⟨rfl,rfl,rfl⟩ := access
      exact stack_authorized (k := 4) (by decide) ⟨i.val,i.isLt,rfl⟩ false
    · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact stack_authorized (k := 0) (by decide) ⟨i.val,i.isLt,rfl⟩ false
      · exact stack_authorized (k := 1) (by decide) ⟨i.val,i.isLt,rfl⟩ false
  | some c =>
    obtain ⟨_, _, _, _, bound⟩ := update_slot changeAt e.valid
    simp only [changeAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    · obtain ⟨rfl,rfl,rfl⟩ := access
      exact stack_authorized (k := 4) (by decide) ⟨i.val,i.isLt,rfl⟩ false
    · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact stack_authorized (k := 2) (by decide) ⟨i.val,i.isLt,rfl⟩ false
      · exact stack_authorized (k := 3) (by decide) ⟨i.val,i.isLt,rfl⟩ false
    · obtain ⟨rfl,rfl,rfl⟩ := access
      exact .inr (.inl (subspan bound ⟨i.val,i.isLt,rfl⟩))
    · obtain ⟨rfl,rfl,rfl⟩ := access
      exact .inr (.inr (subspan (offset := 24) (size := 8) (by decide) ⟨i.val,i.isLt,rfl⟩))
    · obtain ⟨rfl,rfl,rfl⟩ := access
      exact .inr ⟨c, changeAt, i.val, i.isLt, rfl⟩
    · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact stack_authorized (k := 0) (by decide) ⟨i.val,i.isLt,rfl⟩ false
      · exact stack_authorized (k := 1) (by decide) ⟨i.val,i.isLt,rfl⟩ false

theorem footprint {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) {event : Access} (member : event ∈ fullTrace base s g)
    {p n w} (access : (p,n,w) ∈ event.2) (i : Fin n) :
    Authorized s extent g (p + BitVec.ofNat 64 i.val) w := by
  simp only [fullTrace, List.mem_append] at member
  rcases member with (front | nested) | back
  · exact setup_access front access i
  · exact nested_access e nested access i
  · exact return_access e back access i


private theorem handle_ready {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    Conn.ARM64.handle (calleeEntryState base s) = (request s g).event.connection := by
  change (spills s).read64 (input s + 16#64) = _
  rw [← spent_full, ((spent_agree s 4 e.inputFrame).subspan (offset := 16) (size := 8)
    (by decide)).read64]
  rfl

private theorem header_at_handle {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) (handle : Word) (inside : Slot.Handle.index handle < g.count) :
    Conn.ARM64.headerAt (calleeEntryState base s) (Slot.offsetWord (Conn.slotTable g) handle) =
    wordsAt s (g.start + Slot.Handle.index handle * Conn.stride) := by
  have canonical : Slot.low32 handle = BitVec.ofNat 64 (Slot.Handle.index handle) := by
    rw [← Slot.low32_nat, BitVec.ofNat_toNat]
    rfl
  have h := (Slot.recordOffset_word (Conn.slotTable g) (Conn.valid_slot e.valid) inside).1
  rw [Slot.offsetWord, canonical, h]
  change (spills s).read64 (stateWord s _) = _
  rw [← spent_full]
  exact ((spent_agree s 4 e.stateFrame).subspan
    (Slot.record_range _ (Conn.valid_slot e.valid) inside).2.2.1).read64

private theorem index_in_range {extent : Nat} {g : Conn.Geometry} (valid : Conn.Valid extent g)
    (handle : Word) :
    Slot.low32 handle < Slot.countWord (Conn.slotTable g) ↔ Slot.Handle.index handle < g.count := by
  have cap : g.count < 2^64 := by have := valid.countLimit; omega
  simp only [BitVec.lt_def, Slot.low32_nat, Slot.countWord, BitVec.toNat_ofNat,
    Conn.slotTable, Nat.mod_eq_of_lt cap]

theorem trace_public {base : Word} {s t : State} {extent : Nat} {g : Conn.Geometry}
    (es : Entry base s extent g) (et : Entry base t extent g) (view : Public s t g) :
    fullTrace base s g = fullTrace base t g := by
  obtain ⟨nodeEq, inputEq, spEq, handleEq, headers⟩ := view
  have frameEq : frame s = frame t := congrArg (· - 48#64) spEq
  have stackEq (i : Nat) : stackWord s i = stackWord t i := by simp only [stackWord, frameEq]
  have before : setupTrace base s = setupTrace base t := by simp only [setupTrace, stackEq]
  have hs := handle_ready es
  have ht := handle_ready et
  have key : Conn.ARM64.handle (calleeEntryState base s) = Conn.ARM64.handle (calleeEntryState base t) :=
    hs.trans (handleEq.trans ht.symm)
  have reads (h : Slot.low32 (Conn.ARM64.handle (calleeEntryState base s)) <
      Slot.countWord (Conn.slotTable g)) :
      Conn.ARM64.headerAt (calleeEntryState base s)
        (Slot.offsetWord (Conn.slotTable g) (Conn.ARM64.handle (calleeEntryState base s))) =
      Conn.ARM64.headerAt (calleeEntryState base t)
        (Slot.offsetWord (Conn.slotTable g) (Conn.ARM64.handle (calleeEntryState base t))) := by
    have inside := (index_in_range es.valid _).mp h
    rw [← key, header_at_handle es _ inside, header_at_handle et _ inside]
    exact headers _ inside
  have nested := Conn.ARM64.public_trace (conn base) (calleeEntryState base s) (calleeEntryState base t) g
    nodeEq (congrArg (· + 16#64) inputEq) (stackEq 4) frameEq key reads
  have same : resolved s g = resolved t g := by
    unfold resolved Conn.lookup
    rw [handleEq]
    dsimp only
    split <;> rename_i inRange
    · rw [headers _ inRange]
    · rfl
  have tail : returnTrace base s g = returnTrace base t g := by
    by_cases absent : resolved s g = 0
    · simp only [returnTrace, (reference_miss absent).1,
        (reference_miss (same.symm.trans absent)).1, stackEq]
    · have hs := reference_hit (rfl : Conn.lookup g (wordsAt s) (request s g).event.connection =
        resolved s g) absent
      have ht := reference_hit (same.symm : Conn.lookup g (wordsAt t) (request t g).event.connection =
        resolved s g) (fun h => absent h)
      simp only [returnTrace, hs, ht, stackEq, inputEq, stateWord, nodeEq, resolved]
  simp only [fullTrace, before, nested, tail]

theorem timing_exact {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    (fullTrace base s g).length =
      lookupLength s g + (if (reference (request s g) (wordsAt s)).isSome then 20 else 11) := by
  obtain ⟨_, _, count⟩ := Conn.ARM64.equal.timing
  obtain ⟨_, _, inner⟩ := count (conn base) (calleeEntryState base s) extent g (checked_entry e)
  have exactLookup : (Conn.ARM64.fullTrace (conn base) (calleeEntryState base s) g).length =
      lookupLength s g := by
    rw [inner, handle_ready e]
    unfold lookupLength
    dsimp only
    generalize eq : (request s g).event.connection = h at *
    change (13 + (if Slot.low32 h < Slot.countWord (Conn.slotTable g) then
      let r := Conn.ARM64.headerAt (calleeEntryState base s) (Slot.offsetWord (Conn.slotTable g) h)
      if Slot.low32 r = Slot.high32 h then if Slot.high32 r = 0#64 then 18 else 19 else 16
      else 9)) = _
    simp only [index_in_range e.valid h]
    by_cases inside : Slot.Handle.index h < g.count
    · rw [if_pos inside, header_at_handle e h inside]
      have gen (r : Word) : Slot.low32 r = Slot.high32 h ↔ r.toNat % 2^32 = h.toNat / 2^32 := by
        rw [← BitVec.toNat_inj, Slot.low32_nat, Slot.high32_nat]
        rfl
      have live (r : Word) : Slot.high32 r = 0#64 ↔ r.toNat / 2^32 = 0 := by
        rw [← BitVec.toNat_inj, Slot.high32_nat]
        rfl
      simp only [gen, live, show h.toNat % 2^32 = Slot.Handle.index h from rfl, if_pos inside]
    · simp only [if_neg inside, show h.toNat % 2^32 = Slot.Handle.index h from rfl]
  rw [fullTrace, List.length_append, List.length_append, exactLookup]
  cases found : reference (request s g) (wordsAt s) <;>
    simp [setupTrace, returnTrace, found] <;> omega

end Libp2p.OnSent.ARM64
