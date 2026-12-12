import Proofs.QCloseARM64Serial

namespace Libp2p.QClose.ARM64

open Arm64
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open QEvent.ARM64 (x1 x2)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem fetch_patch {base : Addr} {s : State} {a : Addr} {b : BitVec 8}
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

private theorem observed_patch (s : State) (a : Addr) (b : BitVec 8) (inst : Instr) :
    observed (patchState s a b) inst = observed s inst := by
  cases inst <;> try rfl
  all_goals split <;> rfl

private theorem observed_pc (s : State) (inst : Instr) : (observed s inst).1 = s.pc := rfl

private theorem pair_store (m : Memory) (p a left right : Addr) (b : BitVec 8)
    (one : ¬ Span p 8 a) (two : ¬ Span (p + 8#64) 8 a) :
    (((m.write8 a b).write64 p left).write64 (p + 8#64) right) =
      (((m.write64 p left).write64 (p + 8#64) right).write8 a b) := by
  rw [write64_commute_patch _ _ _ _ _ (fun i eq => one ⟨i.val, i.isLt, eq⟩),
    write64_commute_patch _ _ _ _ _ (fun i eq => two ⟨i.val, i.isLt, eq⟩)]

private theorem word_read (s : State) (p a : Addr) (b : BitVec 8)
    (away : ¬ Span p 8 a) (grant : s.mem.canRead p 8 = true) :
    (patchState s a b).mem.canRead p 8 = true :=
  (canRead_patch _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq.symm⟩)).trans grant

private theorem word_write (s : State) (p a : Addr) (b : BitVec 8)
    (grant : s.mem.canWrite p 8 = true) : (patchState s a b).mem.canWrite p 8 = true :=
  (write8_allPerm _ _ _ _ _ _).trans grant

private theorem grants_patch (s : State) (a : Addr) (b : BitVec 8) (inst : Instr)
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


private theorem widths (s : State) (i : Fin 17) :
    ∀ p n w, (p, n, w) ∈ (observed s instructions[i.val]!).2 → n = 8 := by
  have sites : ∀ i : Fin 17, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by
    decide +kernel
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro p n w h
  · change (p, n, w) ∈ [(s.sp + 18446744073709551552#64, 8, true), (s.sp + 18446744073709551552#64 + 8#64, 8, true)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h0 | h1
    · exact h0.2.1
    · exact h1.2.1
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.readReg64 x1 + 0#64, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [(s.sp + 40#64, 8, true), (s.sp + 40#64 + 8#64, 8, true)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h0 | h1
    · exact h0.2.1
    · exact h1.2.1
  · exact (List.not_mem_nil h).elim
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp + 16#64, 8, true), (s.sp + 16#64 + 8#64, 8, true)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h0 | h1
    · exact h0.2.1
    · exact h1.2.1
  · exact (List.not_mem_nil h).elim
  · exact (List.not_mem_nil h).elim
  · exact (List.not_mem_nil h).elim
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp + 32#64, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [(s.sp + 40#64, 8, false), (s.sp + 40#64 + 8#64, 8, false)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h0 | h1
    · exact h0.2.1
    · exact h1.2.1
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.readReg64 x3 + 16#64, 8, true)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [(s.sp, 8, false), (s.sp + 8#64, 8, false)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h0 | h1
    · exact h0.2.1
    · exact h1.2.1
  · exact (List.not_mem_nil h).elim

private theorem loadInput (base : Addr) (s : State) (read : s.mem.canRead (s.readReg64 x1) 8 = true) :
    (program base).evalInst instructions[2]! s =
      (s.writeReg64 x3 (s.mem.read64 (s.readReg64 x1))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 1#5)) 8 = true at read
  simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, read, Memory.readSized, State.writeReg, x1]

private theorem caller_patch (base : Addr) (s : State) (i : Fin 17)
    (a : Addr) (b : BitVec 8) (grant : granted s instructions[i.val]!)
    (safe : PeerSafe (observed s instructions[i.val]!) a) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have sites : ∀ i : Fin 17, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by
    decide +kernel
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let p := frame s
    have l : (p, 8, true) ∈ (observed s instructions[0]!).2 := by
      simp [p, frame, BitVec.sub_eq_add_neg, observed, instructions, evalAddrMode, State.readReg64]
    have r : (p + 8#64, 8, true) ∈ (observed s instructions[0]!).2 := by
      simp [p, frame, BitVec.sub_eq_add_neg, observed, instructions, evalAddrMode, State.readReg64]
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ _ _ l
    have w1 := grant.1 _ _ _ r
    change (program base).evalInst instructions[0]! (patchState s a b) =
      patchState ((program base).evalInst instructions[0]! s) a b
    rw [framePair base (patchState s a b) aligned (word_write s p a b w0) (word_write s _ a b w1),
      framePair base s aligned w0 w1]
    change (((s.setMem ((((s.mem.write8 a b).write64 p (s.readReg64 .x29)).write64
      (p + 8#64) (s.readReg64 .lr)))).writeReg64 .sp p).advancePC) = _
    rw [pair_store s.mem p a _ _ b (safe.2 _ _ _ l) (safe.2 _ _ _ r)]
    rfl
  · change (program base).evalInst instructions[1]! (patchState s a b) =
      patchState ((program base).evalInst instructions[1]! s) a b
    rfl
  · let p := s.readReg64 x1
    have member : (p, 8, false) ∈ (observed s instructions[2]!).2 := by
      simp [p, observed, instructions, evalAddrMode, State.readReg64]
    have readable := grant.1 _ _ _ member
    have away := safe.2 _ _ _ member
    change (program base).evalInst instructions[2]! (patchState s a b) =
      patchState ((program base).evalInst instructions[2]! s) a b
    rw [loadInput base (patchState s a b) (word_read s p a b away readable),
      loadInput base s readable]
    change (((s.setMem (s.mem.write8 a b)).writeReg64 x3 ((s.mem.write8 a b).read64 p)).advancePC) = _
    rw [read64_patch _ _ _ _ (fun i hit => away ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · let p := s.sp + 40#64
    have l : (p, 8, true) ∈ (observed s instructions[3]!).2 := by
      simp [p, frame, BitVec.sub_eq_add_neg, observed, instructions, evalAddrMode, State.readReg64]
    have r : (p + 8#64, 8, true) ∈ (observed s instructions[3]!).2 := by
      simp [p, frame, BitVec.sub_eq_add_neg, observed, instructions, evalAddrMode, State.readReg64]
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ _ _ l
    have w1 := grant.1 _ _ _ r
    change (program base).evalInst (.stp .W64 .x0 x3 (.Offset .sp 40#64)) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 .x0 x3 (.Offset .sp 40#64)) s) a b
    rw [stackPair base (patchState s a b) _ _ _ aligned (word_write s p a b w0) (word_write s _ a b w1),
      stackPair base s _ _ _ aligned w0 w1]
    change ((s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 .x0)).write64
      (p + 8#64) (s.readReg64 x3))).advancePC) = _
    rw [pair_store s.mem p a _ _ b (safe.2 _ _ _ l) (safe.2 _ _ _ r)]
    rfl
  · change (program base).evalInst instructions[4]! (patchState s a b) =
      patchState ((program base).evalInst instructions[4]! s) a b
    rfl
  · change (program base).evalInst instructions[5]! (patchState s a b) =
      patchState ((program base).evalInst instructions[5]! s) a b
    rfl
  · let p := s.sp + 16#64
    have l : (p, 8, true) ∈ (observed s instructions[6]!).2 := by
      simp [p, frame, BitVec.sub_eq_add_neg, observed, instructions, evalAddrMode, State.readReg64]
    have r : (p + 8#64, 8, true) ∈ (observed s instructions[6]!).2 := by
      simp [p, frame, BitVec.sub_eq_add_neg, observed, instructions, evalAddrMode, State.readReg64]
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ _ _ l
    have w1 := grant.1 _ _ _ r
    change (program base).evalInst (.stp .W64 x3 x4 (.Offset .sp 16#64)) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 x3 x4 (.Offset .sp 16#64)) s) a b
    rw [stackPair base (patchState s a b) _ _ _ aligned (word_write s p a b w0) (word_write s _ a b w1),
      stackPair base s _ _ _ aligned w0 w1]
    change ((s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 x3)).write64
      (p + 8#64) (s.readReg64 x4))).advancePC) = _
    rw [pair_store s.mem p a _ _ b (safe.2 _ _ _ l) (safe.2 _ _ _ r)]
    rfl
  · change (program base).evalInst instructions[7]! (patchState s a b) =
      patchState ((program base).evalInst instructions[7]! s) a b
    rfl
  · change (program base).evalInst instructions[8]! (patchState s a b) =
      patchState ((program base).evalInst instructions[8]! s) a b
    rfl
  · change (program base).evalInst instructions[9]! (patchState s a b) =
      patchState ((program base).evalInst instructions[9]! s) a b
    rfl
  · change (program base).evalInst instructions[10]! (patchState s a b) =
      patchState ((program base).evalInst instructions[10]! s) a b
    rw [show instructions[10]! = .cbz .W64 true .x0 20 from rfl,
      Libp2p.ShellAddress.ARM64.branchNonzero, Libp2p.ShellAddress.ARM64.branchNonzero]
    change (if s.readReg64 .x0 != 0 then _ else _) = _
    split <;> rfl
  · let p := s.sp + 32#64
    have member : (p, 8, false) ∈ (observed s instructions[11]!).2 := by
      simp [p, observed, instructions, evalAddrMode, State.readReg64]
    have readable := grant.1 _ _ _ member
    have away := safe.2 _ _ _ member
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst instructions[11]! (patchState s a b) =
      patchState ((program base).evalInst instructions[11]! s) a b
    rw [loadOffset base (patchState s a b) aligned (word_read s p a b away readable),
      loadOffset base s aligned readable]
    change (((s.setMem (s.mem.write8 a b)).writeReg64 x2 ((s.mem.write8 a b).read64 p)).advancePC) = _
    rw [read64_patch _ _ _ _ (fun i hit => away ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · let p := s.sp + 40#64
    have l : (p, 8, false) ∈ (observed s instructions[12]!).2 := by
      simp [p, observed, instructions, evalAddrMode, State.readReg64]
    have r : (p + 8#64, 8, false) ∈ (observed s instructions[12]!).2 := by
      simp [p, observed, instructions, evalAddrMode, State.readReg64]
    have aligned : s.spAligned = true := grant.2 rfl
    have rr0 := grant.1 _ _ _ l
    have rr1 := grant.1 _ _ _ r
    have s0 := safe.2 _ _ _ l
    have s1 := safe.2 _ _ _ r
    change (program base).evalInst instructions[12]! (patchState s a b) =
      patchState ((program base).evalInst instructions[12]! s) a b
    rw [loadQueueHandle base (patchState s a b) aligned (word_read s p a b s0 rr0) (word_read s _ a b s1 rr1),
      loadQueueHandle base s aligned rr0 rr1]
    have e0 := read64_patch s.mem p a b (fun i hit => s0 ⟨i.val, i.isLt, hit.symm⟩)
    have e1 := read64_patch s.mem (p + 8#64) a b (fun i hit => s1 ⟨i.val, i.isLt, hit.symm⟩)
    change (((s.setMem (s.mem.write8 a b)).writeReg64 x3
      ((s.mem.write8 a b).read64 p)).writeReg64 x4 ((s.mem.write8 a b).read64 (p + 8#64))).advancePC = _
    rw [e0, e1]
    rfl
  · change (program base).evalInst instructions[13]! (patchState s a b) =
      patchState ((program base).evalInst instructions[13]! s) a b
    rw [addr_assemble, addr_assemble]
    rfl
  · let p := s.readReg64 x3 + 16#64
    have member : (p, 8, true) ∈ (observed s instructions[14]!).2 := by
      simp [p, observed, instructions, evalAddrMode, State.readReg64]
    have writable := grant.1 _ _ _ member
    have away := safe.2 _ _ _ member
    change (program base).evalInst instructions[14]! (patchState s a b) =
      patchState ((program base).evalInst instructions[14]! s) a b
    rw [storeHandle base (patchState s a b) (word_write s p a b writable),
      storeHandle base s writable]
    change (s.setMem ((s.mem.write8 a b).write64 p (s.readReg64 x4))).advancePC = _
    rw [write64_commute_patch _ _ _ _ _ (fun i hit => away ⟨i.val, i.isLt, hit⟩)]
    rfl
  · let p := s.sp
    have l : (p, 8, false) ∈ (observed s instructions[15]!).2 := by
      simp [p, observed, instructions, evalAddrMode, State.readReg64]
    have r : (p + 8#64, 8, false) ∈ (observed s instructions[15]!).2 := by
      simp [p, observed, instructions, evalAddrMode, State.readReg64]
    have aligned : s.spAligned = true := grant.2 rfl
    have rr0 := grant.1 _ _ _ l
    have rr1 := grant.1 _ _ _ r
    have s0 := safe.2 _ _ _ l
    have s1 := safe.2 _ _ _ r
    change (program base).evalInst instructions[15]! (patchState s a b) =
      patchState ((program base).evalInst instructions[15]! s) a b
    rw [restorePair base (patchState s a b) aligned (word_read s p a b s0 rr0) (word_read s _ a b s1 rr1),
      restorePair base s aligned rr0 rr1]
    have e0 := read64_patch s.mem p a b (fun i hit => s0 ⟨i.val, i.isLt, hit.symm⟩)
    have e1 := read64_patch s.mem (p + 8#64) a b (fun i hit => s1 ⟨i.val, i.isLt, hit.symm⟩)
    change ((((s.setMem (s.mem.write8 a b)).writeReg64 .sp (s.sp + 64#64)).writeReg64 .x29
      ((s.mem.write8 a b).read64 p)).writeReg64 .lr ((s.mem.write8 a b).read64 (p + 8#64))).advancePC = _
    rw [e0, e1]
    rfl
  · change (program base).evalInst instructions[16]! (patchState s a b) =
      patchState ((program base).evalInst instructions[16]! s) a b
    rfl

theorem Step.patch {base : Addr} {s t : State} {event : Access}
    (step : Step base s t event) (a : Addr) (b : BitVec 8) (safe : PeerSafe event a) :
    Step base (patchState s a b) (patchState t a b) event := by
  cases step with
  | caller i live pc fetched grant =>
    have code : ¬ Span s.pc 4 a := safe.1
    have moved := Step.caller (s := patchState s a b) i live pc ((fetch_patch code).trans fetched)
      (grants_patch s a b _ grant safe (widths s i))
    rw [caller_patch base s i a b grant safe, observed_patch] at moved
    exact moved
  | callee site step =>
    rename_i e
    refine .callee site (QEvent.ARM64.observed_patch step a b ?_ ?_)
    · intro i hit
      exact safe.1 ⟨i.val, i.isLt, hit.symm⟩
    · intro w p n seen i hit
      have member : (p, n, w) ∈ (leafAccess e).2 := by simp [leafAccess, seen]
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

end Libp2p.QClose.ARM64
