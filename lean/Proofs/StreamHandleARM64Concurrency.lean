import Proofs.StreamHandleARM64Return
import Proofs.HandleARM64Concurrency

namespace Libp2p.StreamHandle.ARM64

open Arm64
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)
open Handle.ARM64 (x3)

variable [placement : Placement]

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private theorem fetch_patch {base : Val} {s : State} {a : Val} {b : BitVec 8}
    (away : ¬ Span s.pc 4 a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  have agree : Agree (patchState s a b).mem s.mem s.pc 4 := by
    intro q member
    have distinct : q ≠ a := fun eq => away (eq ▸ member)
    simp [patchState, State.setMem, Memory.write8, distinct]
  change (program base).fetchMem (patchState s a b).mem s.pc = _
  unfold Program.fetchMem
  rw [agree.canExec, agree.read32]

omit placement in
private theorem observed_patch (s : State) (a : Val) (b : BitVec 8) (inst : Instr) :
    observed (patchState s a b) inst = observed s inst := by
  cases inst <;> try rfl
  all_goals split <;> rfl

omit placement in
private theorem observed_pc (s : State) (inst : Instr) : (observed s inst).1 = s.pc := rfl

omit placement in
private theorem pair_store (m : Memory) (p a left right : Val) (b : BitVec 8)
    (one : ¬ Span p 8 a) (two : ¬ Span (p + 8#64) 8 a) :
    (((m.write8 a b).write64 p left).write64 (p + 8#64) right) =
      (((m.write64 p left).write64 (p + 8#64) right).write8 a b) := by
  rw [write64_commute_patch _ _ _ _ _ (fun i eq => one ⟨i.val, i.isLt, eq⟩),
    write64_commute_patch _ _ _ _ _ (fun i eq => two ⟨i.val, i.isLt, eq⟩)]

omit placement in
private theorem word_read (s : State) (p a : Val) (b : BitVec 8)
    (away : ¬ Span p 8 a) (grant : s.mem.canRead p 8 = true) :
    (patchState s a b).mem.canRead p 8 = true :=
  (canRead_patch _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq.symm⟩)).trans grant

omit placement in
private theorem word_write (s : State) (p a : Val) (b : BitVec 8)
    (grant : s.mem.canWrite p 8 = true) : (patchState s a b).mem.canWrite p 8 = true :=
  (write8_allPerm _ _ _ _ _ _).trans grant

omit placement in
private theorem grants_patch (s : State) (a : Val) (b : BitVec 8) (inst : Instr)
    (grant : granted s inst) (safe : PeerSafe (observed s inst) a)
    (widths : ∀ p n w, (p, n, w) ∈ (observed s inst).2 → n = 8) :
    granted (patchState s a b) inst := by
  constructor
  · intro p n w member
    rw [observed_patch] at member
    have width := widths p n w member
    subst n
    have allowed := grant.1 p 8 w member
    cases w
    · exact word_read s p a b (safe.2 p 8 false member) allowed
    · exact word_write s p a b allowed
  · cases inst <;> try exact grant.2
    all_goals split <;> exact grant.2

private theorem widths_at (s : State) (i : Fin 14) :
    ∀ p n w, (p, n, w) ∈ (observed s instructions[i.val]!).2 → n = 8 := by
  have sites : ∀ j : Fin 14, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨
      j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by
    decide +kernel
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro p n w h
  · change (p, n, w) ∈ [(s.sp + 18446744073709551568#64, 8, true),
        (s.sp + 18446744073709551568#64 + 8#64, 8, true)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, eq, _⟩ | ⟨_, eq, _⟩ <;> exact eq
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.readReg64 .x1 + 0#64, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [(s.sp + 16#64, 8, true)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [(s.readReg64 .x0 + 1312#64, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [(s.sp + 24#64, 8, true)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp + 32#64, 8, true)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp, 8, false), (s.sp + 8#64, 8, false)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, eq, _⟩ | ⟨_, eq, _⟩ <;> exact eq
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim

omit placement in
private theorem load_patch (s : State) (p a : Val) (b : BitVec 8)
    (away : ¬ Span p 8 a) :
    Handle.ARM64.load (patchState s a b) x3 p = patchState (Handle.ARM64.load s x3 p) a b := by
  unfold Handle.ARM64.load
  change ((s.setMem (s.mem.write8 a b)).writeReg64 x3 ((s.mem.write8 a b).read64 p)).advancePC = _
  rw [read64_patch _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq.symm⟩)]
  rfl

omit placement in
private theorem store_patch (s : State) (p v a : Val) (b : BitVec 8)
    (away : ¬ Span p 8 a) :
    Handle.ARM64.store (patchState s a b) p v = patchState (Handle.ARM64.store s p v) a b := by
  change (s.setMem ((s.mem.write8 a b).write64 p v)).advancePC = _
  rw [write64_commute_patch _ _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq⟩)]
  rfl

omit placement in
private theorem stack_set_patch (s : State) (m : Memory) (sp a : Val) (b : BitVec 8) :
    ((s.setMem (m.write8 a b)).writeReg64 .sp sp).advancePC =
      patchState ((s.setMem m).writeReg64 .sp sp).advancePC a b := by
  simp [patchState, State.setMem, State.writeReg64, State.advancePC]

private theorem instruction_patch (base : Val) (s : State) (i : Fin 14)
    (a : Val) (b : BitVec 8) (grant : granted s instructions[i.val]!)
    (safe : PeerSafe (observed s instructions[i.val]!) a) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have sites : ∀ j : Fin 14, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨
      j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by
    decide +kernel
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have left : (frame s, 8, true) ∈ (observed s instructions[0]!).2 := List.mem_cons_self
    have right : (frame s + 8#64, 8, true) ∈ (observed s instructions[0]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst instructions[0]! (patchState s a b) =
      patchState ((program base).evalInst instructions[0]! s) a b
    have w0 := grant.1 _ _ _ left
    have w1 := grant.1 _ _ _ right
    rw [spill_return base (patchState s a b) aligned (word_write s _ a b w0) (word_write s _ a b w1),
      spill_return base s aligned w0 w1]
    let m := s.mem
    let p := frame s
    change (((s.setMem (((m.write8 a b).write64 p (s.readReg64 .x29)).write64 (p + 8#64)
      (s.readReg64 .lr))).writeReg64 .sp p).advancePC) = _
    rw [pair_store m p a _ _ b (safe.2 _ _ _ left) (safe.2 _ _ _ right)]
    exact stack_set_patch s _ p a b
  · change (program base).evalInst instructions[1]! (patchState s a b) =
      patchState ((program base).evalInst instructions[1]! s) a b
    rw [set_frame, set_frame]
    rfl
  · have member : (s.readReg64 .x1 + 0#64, 8, false) ∈
        (observed s instructions[2]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    rw [BitVec.add_zero] at original avoid
    change (program base).evalInst instructions[2]! (patchState s a b) =
      patchState ((program base).evalInst instructions[2]! s) a b
    rw [read_input base (patchState s a b) (word_read s (s.readReg64 .x1) a b avoid original), read_input base s original]
    exact load_patch s (s.readReg64 .x1) a b avoid
  · have member : (s.sp + 16#64, 8, true) ∈
        (observed s instructions[3]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst (.str .X64 x3 (.Offset .sp 16#64)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 x3 (.Offset .sp 16#64)) s) a b
    rw [stack_store base (patchState s a b) _ aligned (word_write s _ a b original),
      stack_store base s _ aligned original]
    exact store_patch s (s.sp + 16#64) (s.readReg64 x3) a b (safe.2 _ _ _ member)
  · have member : (s.readReg64 .x0 + 1312#64, 8, false) ∈
        (observed s instructions[4]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member

    change (program base).evalInst instructions[4]! (patchState s a b) =
      patchState ((program base).evalInst instructions[4]! s) a b
    rw [read_table base (patchState s a b) (word_read s (s.readReg64 .x0 + 1312#64) a b avoid original), read_table base s original]
    exact load_patch s (s.readReg64 .x0 + 1312#64) a b avoid
  · have member : (s.sp + 24#64, 8, true) ∈
        (observed s instructions[5]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst (.str .X64 x3 (.Offset .sp 24#64)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 x3 (.Offset .sp 24#64)) s) a b
    rw [stack_store base (patchState s a b) _ aligned (word_write s _ a b original),
      stack_store base s _ aligned original]
    exact store_patch s (s.sp + 24#64) (s.readReg64 x3) a b (safe.2 _ _ _ member)
  · change (program base).evalInst instructions[6]! (patchState s a b) =
      patchState ((program base).evalInst instructions[6]! s) a b
    rw [scale_lo, scale_lo]
    rfl
  · change (program base).evalInst instructions[7]! (patchState s a b) =
      patchState ((program base).evalInst instructions[7]! s) a b
    rw [scale_mid, scale_mid]
    rfl
  · change (program base).evalInst instructions[8]! (patchState s a b) =
      patchState ((program base).evalInst instructions[8]! s) a b
    rw [scale_hi, scale_hi]
    rfl
  · have member : (s.sp + 32#64, 8, true) ∈
        (observed s instructions[9]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst (.str .X64 x3 (.Offset .sp 32#64)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 x3 (.Offset .sp 32#64)) s) a b
    rw [stack_store base (patchState s a b) _ aligned (word_write s _ a b original),
      stack_store base s _ aligned original]
    exact store_patch s (s.sp + 32#64) (s.readReg64 x3) a b (safe.2 _ _ _ member)
  · change (program base).evalInst instructions[10]! (patchState s a b) =
      patchState ((program base).evalInst instructions[10]! s) a b
    rw [descriptor, descriptor]
    rfl
  · rfl
  · have left : (s.sp, 8, false) ∈ (observed s instructions[12]!).2 := List.mem_cons_self
    have right : (s.sp + 8#64, 8, false) ∈ (observed s instructions[12]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have avoidLeft := safe.2 _ _ _ left
    have avoidRight := safe.2 _ _ _ right
    have r0 := grant.1 _ _ _ left
    have r1 := grant.1 _ _ _ right
    change (program base).evalInst instructions[12]! (patchState s a b) =
      patchState ((program base).evalInst instructions[12]! s) a b
    rw [restore_return base (patchState s a b) aligned (word_read s _ a b avoidLeft r0) (word_read s _ a b avoidRight r1),
      restore_return base s aligned r0 r1]
    have p0 := read64_patch s.mem s.sp a b (fun i eq => avoidLeft ⟨i.val, i.isLt, eq.symm⟩)
    have p1 := read64_patch s.mem (s.sp + 8#64) a b (fun i eq => avoidRight ⟨i.val, i.isLt, eq.symm⟩)
    change ((((s.setMem (s.mem.write8 a b)).writeReg64 .sp (s.sp + 48#64)).writeReg64
      .x29 ((s.mem.write8 a b).read64 s.sp)).writeReg64 .lr
        ((s.mem.write8 a b).read64 (s.sp + 8#64))).advancePC = _
    rw [p0, p1]
    rfl
  · rfl

theorem Step.patch {base : Val} {s t : State} {event : Access}
    (step : Step base s t event) (a : Val) (b : BitVec 8) (safe : PeerSafe event a) :
    Step base (patchState s a b) (patchState t a b) event := by
  cases step with
  | caller step =>
    cases step with
    | exec i live pc fetched grant =>
      have code : ¬ Span s.pc 4 a := by simpa only [observed_pc] using safe.1
      have moved := WrapperStep.exec (s := patchState s a b) i live pc ((fetch_patch code).trans fetched)
        (grants_patch s a b _ grant safe (widths_at s i))
      rw [instruction_patch base s i a b grant safe, observed_patch] at moved
      exact .caller moved
  | callee site step =>
    refine .callee site (Handle.ARM64.observed_patch step a b ?_ ?_)
    · intro i hit
      exact safe.1 ⟨i.val, i.isLt, hit.symm⟩
    · intro p n w seen i hit
      have member : (p, n, w) ∈ (some (p, n, w)).toList := by simp
      rw [← seen] at member
      exact safe.2 p n w member ⟨i.val, i.isLt, hit.symm⟩

theorem Retires.patch {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (a : BitVec 64) (b : BitVec 8)
    (safe : ∀ e ∈ events, PeerSafe e a) :
    Retires base events (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    exact .next (edge.patch a b (safe _ List.mem_cons_self))
      (ih (fun e mem => safe e (List.mem_cons_of_mem _ mem)))

theorem Retires.patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (writes : List PeerWrite)
    (safe : ∀ w ∈ writes, ∀ e ∈ events, PeerSafe e w.1) :
    Retires base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    exact ih (run.patch w.1 w.2 (safe w List.mem_cons_self))
      (fun k mem => safe k (List.mem_cons_of_mem _ mem))

theorem Retires.schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (slots : List (List PeerWrite))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, ∀ e ∈ events, PeerSafe e w.1) :
    Interleaves base s events slots (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at length
    | cons trailing rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using length)
      subst rest
      simpa using Interleaves.done (base := base) _ trailing
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons first rest =>
      have batch : ∀ w ∈ first, ∀ e' ∈ e :: tail, PeerSafe e' w.1 :=
        fun w hw e' hs => allowed w (by simp [hw]) e' hs
      have patches := run.patches first batch
      cases patches with
      | next step remaining =>
        rw [List.flatten_cons, applyStateWrites_append]
        exact .cpu step (ih remaining rest (by simpa using length) (fun w hw e' hs =>
          allowed w (by simp [hw]) e' (List.mem_cons_of_mem _ hs)))

end Libp2p.StreamHandle.ARM64
