import Proofs.StreamARM64Concurrency
import Proofs.HandleARM64Equal

namespace Libp2p.Stream.ARM64

open Arm64
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (ambient read64_after_write64 write8_perm)

variable [placement : Placement]

omit placement in
theorem final_read (s : State) (g : Geometry) :
    (finalMemory s g).read64 (output s) = result s g :=
  read64_after_write64 _ _ _

omit placement in
theorem final_outside (s : State) (g : Geometry) (a : Val)
    (stack : ¬ Span (frame s) 48 a) (out : ¬ Span (output s) 8 a) :
    (finalMemory s g).cells a = s.mem.cells a := by
  have frozen : Agree (spent s 5) s.mem a 1 := spent_agree s 5 (by
    rintro p ⟨i, hi, eq⟩ inside
    have zero : i = 0 := by omega
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at eq
    exact stack (eq ▸ inside))
  have written : Agree (finalMemory s g) (spent s 5) a 1 :=
    Agree.write64 (fun _ _ => rfl) (by
      rintro p ⟨i, hi, eq⟩ inside
      have zero : i = 0 := by omega
      subst i
      rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at eq
      exact out (eq ▸ inside))
  exact (written.trans frozen) a ⟨0, by decide, (BitVec.add_zero _).symm⟩

omit placement in
private theorem spills_perm (s : State) (m : Memory) (is : List StackWord) (a : Val) :
    (is.foldl (spill s) m).perm a = m.perm a := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
    change (is.foldl (spill s) (spill s m i)).perm a = m.perm a
    rw [ih]
    simp only [spill, Memory.write64, write8_perm]

omit placement in
theorem final_perm (s : State) (g : Geometry) (a : Val) :
    (finalMemory s g).perm a = s.mem.perm a := by
  have outputPerm (m : Memory) (p v : Val) : (m.write64 p v).perm a = m.perm a := by
    simp only [Memory.write64, write8_perm]
  rw [finalMemory, outputPerm]
  exact spills_perm s s.mem _ a

private theorem wrapper_site {base : Val} {s t : State} {event : Access}
    (step : WrapperStep base s t event) : Span base 52 event.1 := by
  cases step with
  | exec i live pc fetched grant =>
    exact ⟨4 * i.val, by have := i.isLt; omega, pc⟩

private theorem wrapper_deterministic {base : Val} {s t u : State} {a b : Access}
    (first : WrapperStep base s t a) (second : WrapperStep base s u b) : t = u := by
  cases first with
  | exec i _ _ found _ =>
    cases second with
    | exec j _ _ other _ =>
      rw [found] at other
      rw [Option.some.inj other]

omit placement in
private theorem leaf_deterministic {base : Val} {s t u : State}
    {a b : Slot.ARM64.Access} (first : Slot.ARM64.ObservedStep base s t a)
    (second : Slot.ARM64.ObservedStep base s u b) : t = u := by
  cases first with
  | exec i _ found _ =>
    cases second with
    | exec j _ other _ =>
      rw [found] at other
      rw [Option.some.inj other]

theorem same_step {base : Val} {s t u : State} {event other : Access}
    (apart : Disjoint base 52 (leaf base) 76)
    (first : Step base s t event) (second : Step base s u other)
    (samePC : event.1 = other.1) : t = u := by
  cases first with
  | caller first =>
    cases second with
    | caller second => exact wrapper_deterministic first second
    | callee mapped _ => exact (apart _ (samePC ▸ wrapper_site first) mapped).elim
  | callee mapped first =>
    cases second with
    | caller second => exact (apart _ (samePC.symm ▸ wrapper_site second) mapped).elim
    | callee _ second => exact leaf_deterministic first second

theorem deterministic {base : Val} {s t u : State} {events : List Access}
    (apart : Disjoint base 52 (leaf base) 76)
    (first : Retires base events s t) (second : Retires base events s u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | next a _ ih =>
    cases second with
    | next b tail =>
      have same := same_step apart a b rfl
      cases same
      exact ih tail

theorem retire_pc {base : Val} {s t : State} {events : List Access}
    (run : Retires base events s t) {event : Access} (mem : event ∈ events) :
    Span base 52 event.1 ∨ Span (leaf base) 76 event.1 := by
  induction run with
  | done => simp at mem
  | next step _ ih =>
    rcases List.mem_cons.mp mem with eq | more
    · subst event
      cases step with
      | caller h => exact .inl (wrapper_site h)
      | callee mapped _ => exact .inr mapped
    · exact ih more

omit placement in
private theorem frame_from_sp {s t : State} (sp : s.sp = t.sp) : frame s = frame t :=
  congrArg (fun p => p + 18446744073709551568#64) sp

theorem public_trace (base : Val) (s t : State) (g : Geometry)
    (state : node s = node t) (arg : input s = input t) (out : output s = output t)
    (stack : s.sp = t.sp) (word : handle s = handle t)
    (record : Slot.low32 (handle s) < Slot.countWord (slotTable g) →
      headerAt s (Slot.offsetWord (slotTable g) (handle s)) =
      headerAt t (Slot.offsetWord (slotTable g) (handle t))) :
    fullTrace base s g = fullTrace base t g := by
  have fp := frame_from_sp stack
  have slots (i : StackWord) : slot s i = slot t i := congrArg (fun p => p + BitVec.ofNat 64 (8*i.val)) fp
  have before : setupTrace base s = setupTrace base t := by
    simp only [setupTrace, slots, state]
  have after : returnTrace base s = returnTrace base t := by
    simp only [returnTrace, slots]
  have path : leafPath s g = leafPath t g := by
    unfold leafPath
    dsimp only
    by_cases inside : Slot.low32 (handle s) < Slot.countWord (slotTable g)
    · have heading := record inside
      simp only [← word, inside, ↓reduceIte] at heading ⊢
      rw [heading]
    · simp only [← word, inside, ↓reduceIte]
  simp only [fullTrace, before, after, leafTrace, path, word, slots, state, arg, out]

private theorem setup_access {base : Val} {s : State} {g : Geometry} (entry : Entry base s extent g)
    {event : Access} (member : event ∈ setupTrace base s)
    {p n w} (access : (p,n,w) ∈ event.2) : AuthorizedAccess s extent p n w := by
  obtain ⟨i, active, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp active
  have fit := entry.valid.inState
  have fixed := entry.valid.startAfterHeader
  have values : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
  · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact .inl ⟨rfl,0,rfl⟩
    · exact .inl ⟨rfl,1,rfl⟩
  · rcases access with ⟨rfl,rfl,rfl⟩
    exact .inr ⟨rfl,.inr ⟨1312,by omega,by decide,rfl⟩⟩
  · rcases access with ⟨rfl,rfl,rfl⟩
    exact .inr ⟨rfl,.inr ⟨1320,by omega,by decide,rfl⟩⟩
  · rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact .inl ⟨rfl,2,rfl⟩
    · exact .inl ⟨rfl,3,rfl⟩
  · rcases access with ⟨rfl,rfl,rfl⟩
    exact .inl ⟨rfl,4,rfl⟩

private theorem leaf_access {base : Val} {s : State} {g : Geometry} (entry : Entry base s extent g)
    {event : Access} (member : event ∈ leafTrace base s g)
    {p n w} (access : (p,n,w) ∈ event.2) : AuthorizedAccess s extent p n w := by
  rw [← leafTrace_eq entry] at member
  obtain ⟨e, taken, rfl⟩ := List.mem_map.mp member
  have dat : e.2 = some (p,n,w) := by
    unfold leafAccess at access
    cases value : e.2 with
    | none => simp [value] at access
    | some t =>
      simp only [value, Option.toList, List.mem_singleton] at access
      exact congrArg some access.symm
  obtain ⟨_, _, _, _, permitted⟩ := Slot.ARM64.equal.memorySafety _ _ _ _ (leaf_entry entry)
  have checked := permitted e taken p n w dat
  cases w
  case true => exact .inr checked
  case false =>
    rcases checked.2 with h | h | h | h | h
    · exact .inr ⟨checked.1, .inl h⟩
    · exact .inl ⟨checked.1, 2, h⟩
    · exact .inl ⟨checked.1, 3, h.trans (by change (slot s 2) + _ = _; unfold slot; rw [BitVec.add_assoc]; rfl)⟩
    · exact .inl ⟨checked.1, 4, h.trans (by change (slot s 2) + _ = _; unfold slot; rw [BitVec.add_assoc]; rfl)⟩
    · exact .inr ⟨checked.1, .inr h⟩

theorem footprint {base : Val} {s : State} {g : Geometry} (entry : Entry base s extent g)
    {event : Access} (member : event ∈ fullTrace base s g) {p n w} (access : (p,n,w) ∈ event.2) :
    AuthorizedAccess s extent p n w := by
  rw [fullTrace, List.mem_append, List.mem_append] at member
  rcases member with setup | leaf | tail
  · exact setup_access entry setup access
  · exact leaf_access entry leaf access
  · simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
      rcases access with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact .inl ⟨rfl,0,rfl⟩
      · exact .inl ⟨rfl,1,rfl⟩
    · exact (List.not_mem_nil access).elim

omit placement in
private theorem restored_gpr (base : Val) (s t : State) (r : BitVec 5)
    (frameReg : r ≠ 29#5) (linkReg : r ≠ 30#5) :
    ((restored base s t).setPC (s.readReg64 .lr)).readReg64 (.gpr r) = t.readReg64 (.gpr r) := by
  simp [restored, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
    frameReg, linkReg]

omit placement in
private theorem read_gpr_other (s : State) (r j : BitVec 5) (v : Val) (different : r ≠ j) :
    (s.writeReg64 (.gpr j) v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  by_cases hj : j = 31#5 <;> by_cases hr : r = 31#5 <;>
    simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, different, hj, hr]

omit placement in
private theorem pc_mem_gpr (s : State) (m : Memory) (pc : Val) (r : BitVec 5) :
    ((s.setMem m).setPC pc).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

omit placement in
private theorem sp_gpr (s : State) (sp : Val) (r : BitVec 5) :
    (s.writeReg64 .sp sp).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem ready_gpr (base : Val) (s : State) (r : BitVec 5) (kept : 9 ≤ r.toNat)
    (frameReg : r ≠ 29#5) (linkReg : r ≠ 30#5) :
    (ready base s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have h1 : r ≠ 1#5 := by intro h; subst r; exact (by decide : ¬9 ≤ (1#5).toNat) kept
  have h2 : r ≠ 2#5 := by intro h; subst r; exact (by decide : ¬9 ≤ (2#5).toNat) kept
  have h3 : r ≠ 3#5 := by intro h; subst r; exact (by decide : ¬9 ≤ (3#5).toNat) kept
  have h4 : r ≠ 4#5 := by intro h; subst r; exact (by decide : ¬9 ≤ (4#5).toNat) kept
  have h5 : r ≠ 5#5 := by intro h; subst r; exact (by decide : ¬9 ≤ (5#5).toNat) kept
  simp only [ready, setup, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, State.readReg64,
    RegFile.read, RegFile.write, h1, h2, h3, h4, h5, frameReg, linkReg]

omit placement in
private theorem leaf_run_deterministic {base : Val} {s t u : State} {events : List Slot.ARM64.Access}
    (first : Slot.ARM64.Retires base events s t) (second : Slot.ARM64.Retires base events s u) :
    t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | next one _ ih =>
    cases second with
    | next two tail =>
      have same := leaf_deterministic one two
      cases same
      exact ih tail

theorem abiExact {base : Val} {s : State} {g : Geometry}
    (entry : Entry base s extent g) :
    ∀ r : BitVec 5, 9 ≤ r.toNat →
      (finalState base s g).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  unfold finalState
  intro r kept
  by_cases frameReg : r = 29#5
  · subst r
    rfl
  by_cases linkReg : r = 30#5
  · subst r
    rfl
  rw [restored_gpr base s _ r frameReg linkReg]
  have abi := Slot.ARM64.equal.abi
  obtain ⟨other, run, _, _, _, registers⟩ := abi (leaf base) (ready base s) extent
    (slotTable g) (leaf_entry entry)
  have specified := (Slot.ARM64.refinement (leaf_entry entry)).1
  rw [leaf_run_deterministic specified run]
  exact (registers r kept).trans (ready_gpr base s r kept frameReg linkReg)

omit placement in
private theorem ambient_restore (base : Val) (s t : State) :
    ambient ((restored base s t).setPC (s.readReg64 .lr)) = ambient (t.writeReg64 .sp s.sp) := rfl

omit placement in
private theorem restore_trace (base : Val) (s t : State) :
    ((restored base s t).setPC (s.readReg64 .lr)).trace = t.trace := rfl

omit placement in
private theorem ambient_gpr (s : State) (r : BitVec 5) (v : Val) :
    ambient (s.writeReg64 (.gpr r) v) = ambient s := by
  simp [ambient, State.writeReg64]

omit placement in
private theorem ambient_pc_mem (s : State) (m : Memory) (pc : Val) :
    ambient ((s.setMem m).setPC pc) = ambient s := rfl

private theorem setup_ambient (base : Val) (s : State) :
    ambient (ready base s) = ambient (s.writeReg64 .sp (frame s)) := rfl

omit placement in
private theorem ambient_sp (s : State) (p : Val) :
    ambient (s.writeReg64 .sp p) = (ambient s).writeReg64 .sp p := rfl

theorem effectsExact {base : Val} {s : State} {g : Geometry}
    (entry : Entry base s extent g) :
    (finalState base s g).trace = s.trace ∧ ambient (finalState base s g) = ambient s := by
  let middle := Slot.ARM64.finalState (ready base s) (slotTable g)
  have core := Slot.ARM64.refinement (leaf_entry entry)
  have traceEq : middle.trace = (ready base s).trace := core.2.2.2.2.2.1
  have ambientEq : ambient middle = ambient (ready base s) := core.2.2.2.2.2.2.2
  unfold finalState
  constructor
  · have e := congrArg State.trace (setup_ambient base s)
    have ambient_trace (t : State) : (ambient t).trace = t.trace := rfl
    have sp_trace (t : State) (p : Val) : (t.writeReg64 .sp p).trace = t.trace := rfl
    have readyTrace : (ready base s).trace = s.trace := by simpa only [ambient_trace, sp_trace] using e
    exact (restore_trace base s middle).trans (traceEq.trans readyTrace)
  · rw [ambient_restore, ambient_sp, ambientEq, setup_ambient, ambient_sp]
    rfl

end Libp2p.Stream.ARM64
