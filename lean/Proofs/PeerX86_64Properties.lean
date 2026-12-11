import Proofs.PeerX86_64Schedule
import Requirements.PeerX86_64Equal

namespace Libp2p.Peer.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open VarintLength.X86_64 (ambient)

variable [placement : Placement]

set_option linter.unusedSimpArgs false

omit placement in
private theorem wrapper_observation_pc (s : Cpu) (i : Instr) : (observation s i).1 = s.rip := by
  cases i with
  | mk op len =>
    cases op <;> try rfl
    · rename_i k size dst src
      cases k <;> cases size <;> rfl
    · rename_i target
      cases target <;> rfl

theorem Step.location {base : Val} {s t : Cpu} {e : Slot.X86_64.Event}
    (edge : Step base s t e) : Span base image.length e.1 ∨ Span (leaf base) Slot.X86_64.image.length e.1 := by
  cases edge with
  | caller h =>
    cases h with
    | exec i _ pc _ =>
      have valid : ∀ i : Fin 25, offsets[i.val]! < 108 := by decide +kernel
      exact .inl ⟨offsets[i.val]!, valid i, (wrapper_observation_pc _ _).trans pc⟩
  | callee mapped _ => exact .inr mapped

theorem Retires.location {base : Val} {s t : Cpu} {es : List Slot.X86_64.Event}
    (run : Retires base es s t) {e : Slot.X86_64.Event} (member : e ∈ es) :
    Span base image.length e.1 ∨ Span (leaf base) Slot.X86_64.image.length e.1 := by
  induction run with
  | done => simp at member
  | next edge _ ih =>
    rcases List.mem_cons.mp member with eq | tail
    · exact eq ▸ edge.location
    · exact ih tail

private theorem wrapper_fetched {base : Val} {s t : Cpu} {e : Slot.X86_64.Event}
    (edge : WrapperStep base s t e) : ∃ inst, fetch base s = some inst ∧ t = step inst s := by
  cases edge with
  | exec i _ _ fetched => exact ⟨_, fetched, rfl⟩

private theorem leaf_fetched {base : Val} {s t : Cpu} {e : Slot.X86_64.Event}
    (edge : Slot.X86_64.ObservedStep (leaf base) s t e) :
    ∃ inst, Slot.X86_64.fetch (leaf base) s = some inst ∧ t = step inst s := by
  cases edge with
  | exec i _ fetched => exact ⟨_, fetched, rfl⟩

private theorem wrapper_location {base : Val} {s t : Cpu} {e : Slot.X86_64.Event}
    (edge : WrapperStep base s t e) : Span base image.length e.1 := by
  cases edge with
  | exec i _ pc _ =>
    have valid : ∀ i : Fin 25, offsets[i.val]! < 108 := by decide +kernel
    exact ⟨offsets[i.val]!, valid i, (wrapper_observation_pc _ _).trans pc⟩

theorem Step.unique {base : Val} {s a b : Cpu} {e : Slot.X86_64.Event}
    (apart : Disjoint base image.length (leaf base) Slot.X86_64.image.length)
    (one : Step base s a e) (other : Step base s b e) : a = b := by
  cases one with
  | caller w =>
    cases other with
    | caller w' =>
      obtain ⟨i, decoded, same⟩ := wrapper_fetched w
      obtain ⟨j, decoded', same'⟩ := wrapper_fetched w'
      rw [same, same', Option.some.inj (decoded.symm.trans decoded')]
    | callee there _ => exact False.elim (apart _ (wrapper_location w) there)
  | callee there c =>
    cases other with
    | caller w => exact False.elim (apart _ (wrapper_location w) there)
    | callee _ c' =>
      obtain ⟨i, decoded, same⟩ := leaf_fetched c
      obtain ⟨j, decoded', same'⟩ := leaf_fetched c'
      rw [same, same', Option.some.inj (decoded.symm.trans decoded')]

theorem Retires.unique {base : Val} {s t u : Cpu} {events : List Slot.X86_64.Event}
    (apart : Disjoint base image.length (leaf base) Slot.X86_64.image.length)
    (one : Retires base events s t) (other : Retires base events s u) : t = u := by
  induction one generalizing u with
  | done => cases other; rfl
  | next first rest ih =>
    cases other with
    | next next tail =>
      have same := first.unique apart next
      subst same
      exact ih tail

omit placement in
private theorem slot_bytes (s : Cpu) (i : StackWord) (privateOnly : i ≠ 4) :
    ∀ j : Fin 8, Span (privateStack s) 96 (slot s i + BitVec.ofNat 64 j.val) := by
  have bound : ∀ i : StackWord, i ≠ 4 → offset i + 8 ≤ 96 := by decide +kernel
  intro j
  refine ⟨offset i + j.val, by have := bound i privateOnly; have := j.isLt; omega, ?_⟩
  rw [slot, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxHeartbeats 2000000 in
omit placement in
theorem outside {base : Val} {s : Cpu} {g : Geometry} {a : Val}
    (frame : ¬ Span (privateStack s) 96 a) (out : ¬ Span s.regs.rdx 8 a) :
    (returnMemory base s g).read a = s.mem.read a := by
  have readable (b : Val) (atB : Span a 1 b) : b = a := by
    rcases atB with ⟨j, hj, rfl⟩
    have : j = 0 := by omega
    subst j
    simp
  have apart (i : StackWord) (h : i ≠ 4) : Disjoint a 1 (slot s i) 8 := by
    intro b atB hit
    rcases hit with ⟨j, hj, rfl⟩
    exact frame (readable _ atB ▸ slot_bytes s i h ⟨j,hj⟩)
  have old (i : StackWord) (h : i ≠ 4) (m : Mem) :
      Agree (spillSlot base s m i) m a 1 :=
    Agree.writeWord (fun _ _ => rfl) (apart i h)
  have initial : Agree (spent base s) s.mem a 1 := by
    simp only [spent, List.foldl_cons, List.foldl_nil]
    intro b hit
    rw [old 3 (by decide) _ b hit, old 2 (by decide) _ b hit,
        old 1 (by decide) _ b hit, old 0 (by decide) _ b hit,
        old 6 (by decide) _ b hit, old 5 (by decide) _ b hit]
  have temp : Agree (leafMemory base s g) s.mem a 1 :=
    Agree.writeWord initial (apart 7 (by decide))
  have final : Agree (returnMemory base s g) s.mem a 1 :=
    Agree.writeWord temp (fun b atB hit => out (readable b atB ▸ hit))
  exact final a ⟨0, by decide, by simp⟩

theorem footprint {base : Val} {s : Cpu} {g : Geometry} (entry : Entry base s extent g)
    {e : Slot.X86_64.Event} (member : e ∈ trace base s g) {write : Bool} {address : Val} {n : Nat}
    (found : (write, address, n) ∈ e.2) : AuthorizedAccess s extent write address n := by
  have stack (i : StackWord) : Span (privateStack s) 104 (slot s i) :=
    slot_in_frame s i _ ⟨0, by decide, (BitVec.add_zero _).symm⟩
  have writable (i : StackWord) (small : i ≠ 4) : Span (privateStack s) 96 (slot s i) := by
    have h := slot_bytes s i small 0
    simpa only [Fin.val_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h
  have startFits := entry.valid.startAfterHeader
  have endFits := entry.valid.inState
  simp only [trace, List.mem_append] at member
  rcases member with (setup | callee) | tail
  · obtain ⟨i, small, rfl⟩ := List.mem_map.mp setup
    have bound := List.mem_range.mp small
    have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at found
    all_goals try contradiction
    all_goals rcases found with ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, Or.inr (by simpa only [show slot s 5 = frame s + 56#64 from (frame_offset s 56).symm] using writable 5 (by decide))⟩
    · exact .inl ⟨rfl, Or.inr (by simpa only [show slot s 6 = frame s + 64#64 from (frame_offset s 64).symm] using writable 6 (by decide))⟩
    · exact .inl ⟨rfl, Or.inr (Or.inr ⟨1328, by omega, by decide, rfl⟩)⟩
    · exact .inl ⟨rfl, Or.inr ((slot0 s) ▸ writable 0 (by decide))⟩
    · exact .inl ⟨rfl, Or.inr (Or.inr ⟨1336, by omega, by decide, rfl⟩)⟩
    · exact .inl ⟨rfl, Or.inr ((slot1 s) ▸ writable 1 (by decide))⟩
    · exact .inl ⟨rfl, Or.inr ((slot2 s) ▸ writable 2 (by decide))⟩
    · exact .inl ⟨rfl, Or.inr ((slot3 s) ▸ writable 3 (by decide))⟩
  · rw [← leaf_trace entry] at callee
    obtain ⟨_, _, _, access⟩ := Slot.X86_64.equal.memorySafety _ _ _ _ (leaf_entry entry)
    have safe := access e callee address n write found
    obtain ⟨_, _, _, node, desc, inp, out, sp, _⟩ := checked_setup entry
    refine .inl ⟨safe.1, ?_⟩
    cases write
    case true =>
      rw [if_pos rfl, out] at safe
      exact Or.inr (safe.2 ▸ writable 7 (by decide))
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte, node, desc, inp, sp] at safe
      rcases safe.2 with rfl | rfl | rfl | rfl | rfl | within
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((slot0 s) ▸ stack 0))
      · exact Or.inr (Or.inl ((slot1 s) ▸ stack 1))
      · exact Or.inr (Or.inl ((slot2 s) ▸ stack 2))
      · exact Or.inr (Or.inl ((slot3 s) ▸ stack 3))
      · exact Or.inr (Or.inr within)
  · simp only [returnTrace, List.mem_append] at tail
    rcases tail with (start | gate) | suffix
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at start
      rcases start with rfl | rfl | rfl <;> simp at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      exact .inl ⟨rfl, Or.inr (Or.inl (stack 7))⟩
    · split at gate
      · simp at gate
      · rename_i nonzero
        simp only [List.mem_cons, List.not_mem_nil, or_false] at gate
        rcases gate with rfl | rfl | rfl | rfl | rfl <;> simp at found
        · obtain ⟨rfl, rfl, rfl⟩ := found
          exact .inl ⟨rfl, Or.inr (Or.inl (stack 5))⟩
        · obtain ⟨rfl, rfl, rfl⟩ := found
          obtain ⟨_, aligned, fits, bound⟩ := candidate_bounds entry.valid
            (fun off => s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off))
            (s.mem.readSize .q s.regs.rsi) nonzero
          have rawNat : (rawResult s g).toNat =
              Slot.lookup (slotTable g)
                (fun off => s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off))
                (s.mem.readSize .q s.regs.rsi) := by
            simp only [rawResult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
          have align4 : ((rawResult s g).toNat + 4) % 4 = 0 := by
            rw [rawNat]
            omega
          exact .inr ⟨rfl, rfl, (rawResult s g).toNat + 4, by rw [rawNat]; omega, align4,
            by simp [resultAddr, BitVec.ofNat_add, BitVec.add_assoc]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at suffix
      rcases suffix with rfl | rfl | rfl | rfl | rfl <;> simp at found
      · obtain ⟨rfl, rfl, rfl⟩ := found
        exact .inl ⟨rfl, Or.inr (Or.inl (stack 6))⟩
      · obtain ⟨rfl, rfl, rfl⟩ := found
        exact .inl ⟨rfl, Or.inl rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := found
        exact .inl ⟨rfl, Or.inr (Or.inl ((slot4 s) ▸ stack 4))⟩

set_option maxHeartbeats 2000000 in
theorem trace_public (base : Val) (s t : Cpu) (g : Geometry) (valid : Valid extent g)
    (state : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi)
    (output : s.regs.rdx = t.regs.rdx) (stack : s.regs.rsp = t.regs.rsp)
    (handle : Slot.X86_64.handle (traceState s) = Slot.X86_64.handle (traceState t))
    (header : Slot.low32 (Slot.X86_64.handle (traceState s)) < Slot.countWord (slotTable g) →
      Slot.X86_64.header (traceState s) (slotTable g) = Slot.X86_64.header (traceState t) (slotTable g)) :
    trace base s g = trace base t g := by
  have setupSame : setupTrace base s = setupTrace base t := by
    simp only [setupTrace, descriptor, frame, privateStack, state, stack]
  have leaves : leafTrace base s g = leafTrace base t g := by
    change Slot.X86_64.trace (leaf base) (traceState s) (slotTable g) =
      Slot.X86_64.trace (leaf base) (traceState t) (slotTable g)
    unfold Slot.X86_64.trace
    have path : Slot.X86_64.path (traceState s) (slotTable g) =
        Slot.X86_64.path (traceState t) (slotTable g) := by
      by_cases inside : Slot.low32 (Slot.X86_64.handle (traceState s)) < Slot.countWord (slotTable g)
      · simp only [Slot.X86_64.path, ← handle, inside, ↓reduceIte, header inside]
      · simp only [Slot.X86_64.path, ← handle, inside, ↓reduceIte]
    rw [path]
    apply List.map_congr_left
    intro i _
    unfold Slot.X86_64.expect
    congr 1
    split <;> try rw [handle]
    all_goals simp only [traceState, descriptor, frame, privateStack, slot, state, input, output, stack]
  have raw : rawResult s g = rawResult t g := by
    change Slot.X86_64.result (traceState s) (slotTable g) = Slot.X86_64.result (traceState t) (slotTable g)
    unfold Slot.X86_64.result
    rw [← Slot.lookup_word _ (valid_slot valid), ← Slot.lookup_word _ (valid_slot valid)]
    by_cases inside : Slot.low32 (Slot.X86_64.handle (traceState s)) < Slot.countWord (slotTable g)
    · have insideT : Slot.low32 (Slot.X86_64.handle (traceState t)) < Slot.countWord (slotTable g) := by
        rw [← handle]; exact inside
      simp only [inside, insideT, if_true]
      change (if Slot.isLive (Slot.X86_64.header (traceState s) (slotTable g))
        (Slot.X86_64.handle (traceState s)) then _ else _) =
        (if Slot.isLive (Slot.X86_64.header (traceState t) (slotTable g))
        (Slot.X86_64.handle (traceState t)) then _ else _)
      rw [header inside, handle]
    · have insideT : ¬ Slot.low32 (Slot.X86_64.handle (traceState t)) < Slot.countWord (slotTable g) := by
        rwa [← handle]
      simp only [inside, insideT, if_false]
  simp only [trace, setupSame, leaves, returnTrace, raw, resultAddr, state, output, slot, privateStack, stack]

end Libp2p.Peer.X86_64
