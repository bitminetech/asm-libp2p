import Proofs.QResetARM64Concurrency

namespace Libp2p.QReset.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open VarintLength.ARM64 (ambient write8_perm write64_outside)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 9000

private theorem wrapper_range {base : Addr} {s t : State} {event : Access}
    (step : Step base s t event) :
    Span base 68 event.1 ∨ Span (callee base) 84 event.1 := by
  cases step with
  | caller i _ pc _ _ => exact .inl ⟨4 * i.val, by have := i.isLt; omega, pc⟩
  | callee range _ => exact .inr range

theorem trace_range {base : Addr} {s t : State} {es : List Access}
    (path : Retires base es s t) {e : Access} (included : e ∈ es) :
    Span base 68 e.1 ∨ Span (callee base) 84 e.1 := by
  induction path with
  | done => simp at included
  | next one _ ih =>
    rcases List.mem_cons.mp included with rfl | later
    · exact wrapper_range one
    · exact ih later

private theorem separate_code (base : Addr) : Disjoint base 68 (callee base) 84 := by
  rintro a ⟨i, hi, here⟩ ⟨j, hj, there⟩
  have same := here.symm.trans there
  change base + BitVec.ofNat 64 i = base - 240#64 + BitVec.ofNat 64 j at same
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
  have cancel := (BitVec.add_right_inj base).mp same
  have moved := congrArg (fun a => 240#64 + a) cancel
  change 240#64 + BitVec.ofNat 64 i = 240#64 + ((-240#64) + BitVec.ofNat 64 j) at moved
  rw [← BitVec.add_assoc, show 240#64 + (-240#64) = 0#64 from rfl, BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  have hi' : i < 2^64 := by omega
  have hj' : j < 2^64 := by omega
  have sum : 240 + i < 2^64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj',
    show (240#64).toNat = 240 from rfl, Nat.mod_eq_of_lt sum] at n
  omega

private theorem same_step {base : Addr} {s t u : State} {e f : Access}
    (a : Step base s t e) (b : Step base s u f) (same : e.1 = f.1) : t = u := by
  cases a with
  | caller i live pc found grant =>
    cases b with
    | caller j _ _ other _ =>
      rw [found] at other
      rw [Option.some.inj other]
    | callee range leaf =>
      have inside : Span base 68 s.pc := ⟨4 * i.val, by have := i.isLt; omega, pc⟩
      exact (separate_code base _ (same ▸ inside) range).elim
  | callee range leaf =>
    cases b with
    | caller i _ pc _ _ =>
      have inside : Span base 68 s.pc := ⟨4 * i.val, by have := i.isLt; omega, pc⟩
      exact (separate_code base _ (same.symm ▸ inside) range).elim
    | callee _ other =>
      cases leaf with
      | exec _ found _ _ =>
        cases other with
        | exec _ fetched _ _ =>
          rw [found] at fetched
          rw [Option.some.inj fetched]

theorem serial_unique {base : Addr} {s t u : State} {es : List Access}
    (a : Retires base es s t) (b : Retires base es s u) : t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next left _ ih =>
    cases b with
    | next right tail =>
      cases same_step left right rfl
      exact ih tail

private theorem before_word (m : Memory) (p v a : Addr) (outside : ¬ Span p 8 a) :
    (m.write64 p v).cells a = m.cells a :=
  write64_outside _ _ _ _ (fun i hit => outside ⟨i.val, i.isLt, hit⟩)

private theorem stack_outside (s : State) (q : Input) (a : Addr)
    (outside : ¬ Span (frame s) 64 a) : (stackWrites s q s.mem).cells a = s.mem.cells a := by
  have one (i : StackWord) : ¬ Span (slot s i.val) 8 a := by
    intro h
    exact outside (subspan (offset := 8 * i.val) (by have := i.isLt; omega) h)
  have spillOne (m : Memory) (i : StackWord) :
      (spill s q m i).cells a = m.cells a := before_word _ _ _ _ (one i)
  change (([0, 1, 5, 6, 2, 3] : List StackWord).foldl (spill s q) s.mem).cells a = _
  simp only [List.foldl_cons, List.foldl_nil, spillOne]

private theorem record_byte {s : State} {q : Input} {a : Addr} (off : Nat) (bound : off + 8 ≤ 32)
    (inside : Span (queueWord s ((reservation q).offset + off)) 8 a) :
    Span (queueWord s (reservation q).offset) 32 a := by
  apply subspan (offset := off) bound
  simpa only [queueWord, BitVec.ofNat_add, BitVec.add_assoc] using inside

theorem outside_final (s : State) (q : Input) (a : Addr)
    (outside : ¬ Span (frame s) 64 a) (queue : ¬ QueueWrites s q a) :
    (finalMemory s q).cells a = s.mem.cells a := by
  by_cases fits : q.fits
  · have count : ¬ Span (queueWord s 16) 8 a := fun hit => queue ⟨fits, .inl hit⟩
    have record (i : Nat) (inside : i + 8 ≤ 32) :
        ¬ Span (queueWord s ((reservation q).offset + i)) 8 a :=
      fun hit => queue ⟨fits, .inr (record_byte i inside hit)⟩
    have allocated : ¬ Span (slot s 4) 8 a :=
      fun hit => outside (subspan (offset := 32) (by decide : 32 + 8 ≤ 64) hit)
    simp only [finalMemory, reference, fits, if_true]
    have pos : (reservation q).offset = QRoom.headerBytes + q.header.count.toNat := rfl
    rw [← pos]
    have first : ¬ Span (queueWord s (reservation q).offset) 8 a := by simpa using record 0 (by decide)
    rw [before_word _ _ _ _ (record 16 (by decide)), before_word _ _ _ _ allocated,
      before_word _ _ _ _ (record 8 (by decide)), before_word _ _ _ _ first,
      before_word _ _ _ _ (record 24 (by decide)), before_word _ _ _ _ count]
    exact stack_outside s q a outside
  · simp only [finalMemory, reference, fits, if_false]
    exact stack_outside s q a outside

theorem perm_final (s : State) (q : Input) (a : Addr) : (finalMemory s q).perm a = s.mem.perm a := by
  have word (m : Memory) (p v : Addr) : (m.write64 p v).perm a = m.perm a := by
    simp only [Memory.write64, write8_perm]
  by_cases fits : q.fits <;> simp [finalMemory, stackWrites, reference, fits, word]

private theorem stack_at {s : State} {q : Input} (slotIndex : StackWord) (wordByte : Fin 8) (w : Bool) :
    Authorized s q (slot s slotIndex.val + BitVec.ofNat 64 wordByte.val) w :=
  .inl (subspan (offset := 8 * slotIndex.val) (by have := slotIndex.isLt; omega)
    ⟨wordByte.val, wordByte.isLt, rfl⟩)

private theorem argument_at {s : State} {q : Input} (i : Fin 8) :
    Authorized s q (inputAddress s + BitVec.ofNat 64 i.val) false :=
  .inr (.inl ⟨i.val, i.isLt, rfl⟩)

private theorem queue_read_at {s : State} {q : Input} (off : Nat) (fit : off + 8 ≤ q.header.size.toNat)
    (i : Fin 8) : Authorized s q (queueWord s off + BitVec.ofNat 64 i.val) false :=
  .inr (.inr (queue_word_span fit _ ⟨i.val, i.isLt, rfl⟩))

private theorem count_at {s : State} {q : Input} (fit : q.fits) (i : Fin 8) :
    Authorized s q (queueWord s 16 + BitVec.ofNat 64 i.val) true :=
  .inr ⟨fit, .inl ⟨i.val, i.isLt, rfl⟩⟩

private theorem record_at {s : State} {q : Input} (fit : q.fits) (off : Nat) (bound : off + 8 ≤ 32)
    (i : Fin 8) : Authorized s q (queueWord s ((reservation q).offset + off) + BitVec.ofNat 64 i.val) true :=
  .inr ⟨fit, .inr (record_byte off bound ⟨i.val, i.isLt, rfl⟩)⟩

private theorem setup_access {base : Addr} {s : State} {q : Input} {e : Access}
    (member : e ∈ setupTrace base s) {p n w} (access : (p, n, w) ∈ e.2) (i : Fin n) :
    Authorized s q (p + BitVec.ofNat 64 i.val) w := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
  dsimp only at access
  split at access
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack_at 0 i true
    · exact stack_at 1 i true
  · simp only [List.mem_singleton, Prod.mk.injEq] at access
    obtain ⟨rfl, rfl, rfl⟩ := access
    exact argument_at i
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack_at 5 i true
    · exact stack_at 6 i true
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack_at 2 i true
    · exact stack_at 3 i true
  · exact (List.not_mem_nil access).elim

private theorem leaf_write_active {q : Input} (layout : QRoom.EventListCapacity q.header) {j : Nat}
    (included : j ∈ QEvent.ARM64.path (reservation q))
    (writes : j = 11 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16) : q.fits := by
  by_cases fits : q.fits
  · exact fits
  · have no : ¬ (reservation q).enough := fun h => fits ((reservation_fits q layout).mp h)
    simp [QEvent.ARM64.path, no, List.mem_append] at included
    omega

private theorem leaf_access {base : Addr} {s : State} {q : Input} {e : Access}
    (entry : Entry base s q) (member : e ∈ leafTrace base s q) {p n w}
    (access : (p, n, w) ∈ e.2) (i : Fin n) :
    Authorized s q (p + BitVec.ofNat 64 i.val) w := by
  obtain ⟨j, onPath, rfl⟩ := List.mem_map.mp member
  have header : 24 ≤ q.header.size.toNat := by
    have h := entry.queueLayout.2.1
    unfold QRoom.headerBytes at h
    omega
  have written (j) (member : j ∈ QEvent.ARM64.path (reservation q))
      (write : j = 11 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16) : q.fits :=
    leaf_write_active entry.queueLayout member write
  dsimp only at access
  split at access
  all_goals simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at access
  all_goals first | contradiction | obtain ⟨rfl, rfl, rfl⟩ := access
  · exact stack_at 2 i false
  · exact stack_at 3 i false
  · exact queue_read_at 0 (by omega) i
  · exact queue_read_at 16 (by omega) i
  · exact count_at (written 11 onPath (by decide)) i
  · rw [reservation_last]
    exact record_at (written 13 onPath (by decide)) 24 (by decide) i
  · exact record_at (written 14 onPath (by decide)) 0 (by decide) i
  · exact record_at (written 15 onPath (by decide)) 8 (by decide) i
  · exact stack_at 4 i true

private theorem return_access {base : Addr} {s : State} {q : Input} {e : Access}
    (member : e ∈ returnTrace base s q) {p n w} (access : (p, n, w) ∈ e.2) (i : Fin n) :
    Authorized s q (p + BitVec.ofNat 64 i.val) w := by
  by_cases fit : q.fits
  · simp only [returnTrace, fit, if_true, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at access
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    · obtain ⟨rfl, rfl, rfl⟩ := access
      exact stack_at 4 i false
    · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact stack_at 5 i false
      · exact stack_at 6 i false
    · obtain ⟨rfl, rfl, rfl⟩ := access
      exact record_at fit 16 (by decide) i
    · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact stack_at 0 i false
      · exact stack_at 1 i false
  · simp only [returnTrace, fit, if_false, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals dsimp only at access
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack_at 0 i false
    · exact stack_at 1 i false

theorem trace_access {base : Addr} {s : State} {q : Input} (entry : Entry base s q) :
    ∀ e ∈ fullTrace base s q, ∀ p n w, (p, n, w) ∈ e.2 → ∀ i : Fin n,
      Authorized s q (p + BitVec.ofNat 64 i.val) w := by
  intro e included p n w access i
  simp only [fullTrace, List.mem_append] at included
  rcases included with (setup | leaf) | after
  · exact setup_access setup access i
  · exact leaf_access entry leaf access i
  · exact return_access after access i

theorem public_trace {base : Addr} {s t : State} {q r : Input}
    (state : events s = events t) (arg : inputAddress s = inputAddress t)
    (sp : s.sp = t.sp) (header : q.header = r.header) :
    fullTrace base s q = fullTrace base t r := by
  have frames : frame s = frame t := congrArg (fun z => z - 64) sp
  have stack (i : Nat) : slot s i = slot t i := congrArg (fun z => z + BitVec.ofNat 64 (8*i)) frames
  have slots (i : Nat) : queueWord s i = queueWord t i :=
    congrArg (fun z => z + BitVec.ofNat 64 i) state
  have res : reservation q = reservation r := by simp [reservation, header]
  have fits : q.fits = r.fits := by simp [Input.fits, header]
  have setup : setupTrace base s = setupTrace base t := by
    unfold setupTrace
    apply List.map_congr_left
    intro j _
    congr 1
    split <;> simp [stack, arg]
  have leaf : leafTrace base s q = leafTrace base t r := by
    unfold leafTrace
    rw [res]
    apply List.map_congr_left
    intro j _
    congr 1
    split <;> simp [stack, slots]
  have tail : returnTrace base s q = returnTrace base t r := by
    simp only [returnTrace, stack, slots, header, fits]
  simp only [fullTrace, setup, leaf, tail]

theorem trace_length {base : Addr} {s : State} {q : Input} (entry : Entry base s q) :
    (fullTrace base s q).length = if q.fits then 36 else 23 := by
  have equal : (reservation q).enough ↔ q.fits := reservation_fits q entry.queueLayout
  by_cases fits : q.fits <;>
    simp [fullTrace, setupTrace, leafTrace, returnTrace, QEvent.ARM64.path, equal, fits]

end Libp2p.QReset.ARM64
