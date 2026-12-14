import Proofs.OnSentARM64Serial
import Requirements.OnSentARM64Equal

namespace Libp2p.OnSent.ARM64

open Arm64
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)




set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private theorem fetch_patch {base : Word} {s : State} {a : Word} {b : BitVec 8}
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

private theorem observed_patch (s : State) (a : Word) (b : BitVec 8) (inst : Instr) :
    observed (patchState s a b) inst = observed s inst := by
  cases inst <;> try rfl
  all_goals split <;> rfl

private theorem observed_pc (s : State) (inst : Instr) : (observed s inst).1 = s.pc := rfl

private theorem pair_store (m : Memory) (p a left right : Word) (b : BitVec 8)
    (one : ¬ Span p 8 a) (two : ¬ Span (p + 8#64) 8 a) :
    (((m.write8 a b).write64 p left).write64 (p + 8#64) right) =
      (((m.write64 p left).write64 (p + 8#64) right).write8 a b) := by
  rw [write64_commute_patch _ _ _ _ _ (fun i eq => one ⟨i.val, i.isLt, eq⟩),
    write64_commute_patch _ _ _ _ _ (fun i eq => two ⟨i.val, i.isLt, eq⟩)]

private theorem word_read (s : State) (p a : Word) (b : BitVec 8)
    (away : ¬ Span p 8 a) (grant : s.mem.canRead p 8 = true) :
    (patchState s a b).mem.canRead p 8 = true :=
  (canRead_patch _ _ _ _ (fun i eq => away ⟨i.val, i.isLt, eq.symm⟩)).trans grant

private theorem word_write (s : State) (p a : Word) (b : BitVec 8)
    (grant : s.mem.canWrite p 8 = true) : (patchState s a b).mem.canWrite p 8 = true :=
  (write8_allPerm _ _ _ _ _ _).trans grant

private theorem grants_patch (s : State) (a : Word) (b : BitVec 8) (inst : Instr)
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


private theorem widths_at (s : State) (i : Fin 21) :
    ∀ p n w, (p, n, w) ∈ (observed s instructions[i.val]!).2 → n = 8 := by
  have indices : ∀ j : Fin 21, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 := by decide +kernel
  rcases indices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro p n w member
  all_goals
    first
    | exact (List.not_mem_nil member).elim
    | change (p,n,w) ∈ [(_,8,_)] at member
      simp only [List.mem_singleton, Prod.mk.injEq] at member
      exact member.2.1
    | change (p,n,w) ∈ [(_,8,_),(_,8,_)] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
      rcases member with one | two
      · exact one.2.1
      · exact two.2.1

private theorem instruction_patch (base : Word) (s : State) (i : Fin 21)
    (a : Word) (b : BitVec 8) (grant : granted s instructions[i.val]!)
    (safe : PeerSafe (observed s instructions[i.val]!) a) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have indices : ∀ j : Fin 21, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 := by decide +kernel
  rcases indices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have left : (frame s, 8, true) ∈ (observed s instructions[0]!).2 := by
      simp only [frame, BitVec.sub_eq_add_neg]
      exact List.mem_cons_self
    have right : (frame s + 8#64, 8, true) ∈ (observed s instructions[0]!).2 := by
      simp only [frame, BitVec.sub_eq_add_neg]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have r0 := grant.1 _ _ _ left
    have r1 := grant.1 _ _ _ right
    have away0 := safe.2 _ _ _ left
    have away1 := safe.2 _ _ _ right
    change (program base).evalInst instructions[0]! (patchState s a b) =
      patchState ((program base).evalInst instructions[0]! s) a b
    have pframe : frame (patchState s a b) = frame s := rfl
    rw [framePair base (patchState s a b) aligned (pframe.symm ▸ word_write s _ a b r0)
      (pframe.symm ▸ word_write s _ a b r1),
      framePair base s aligned r0 r1]
    let p := frame s
    have memory := pair_store s.mem p a (s.readReg64 .x29) (s.readReg64 .lr) b away0 away1
    exact congrArg (fun m => ((s.setMem m).writeReg64 .sp p).advancePC) memory
  · rfl
  · have left : (s.sp + 16#64, 8, true) ∈ (observed s instructions[2]!).2 := List.mem_cons_self
    have right : (s.sp + 16#64 + 8#64, 8, true) ∈ (observed s instructions[2]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have r0 := grant.1 _ _ _ left
    have r1 := grant.1 _ _ _ right
    have away0 := safe.2 _ _ _ left
    have away1 := safe.2 _ _ _ right
    change (program base).evalInst instructions[2]! (patchState s a b) =
      patchState ((program base).evalInst instructions[2]! s) a b
    change (program base).evalInst (.stp .W64 .x0 .x1 (.Offset .sp 16)) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 .x0 .x1 (.Offset .sp 16)) s) a b
    rw [stackPair base (patchState s a b) 16 .x0 .x1 aligned
      (word_write s _ a b r0) (word_write s _ a b r1), stackPair base s 16 .x0 .x1 aligned r0 r1]
    have memory := pair_store s.mem (s.sp + 16#64) a (s.readReg64 .x0) (s.readReg64 .x1) b away0 away1
    exact congrArg (fun m => (s.setMem m).advancePC) memory
  · rfl
  · rfl
  · rfl
  · have member : (s.sp + 32#64, 8, false) ∈
        (observed s instructions[6]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    change (program base).evalInst instructions[6]! (patchState s a b) =
      patchState ((program base).evalInst instructions[6]! s) a b
    have aligned : s.spAligned = true := grant.2 rfl
    rw [load_result base (patchState s a b) aligned (word_read s _ a b avoid original),
      load_result base s aligned original]
    let p := (s.sp + 32#64)
    change ((patchState s a b).writeReg64 .x8 ((s.mem.write8 a b).read64 p)).advancePC = _
    rw [read64_patch _ _ _ _ (fun k eq => avoid ⟨k.val, k.isLt, eq.symm⟩)]
    rfl
  · change (program base).evalInst instructions[7]! (patchState s a b) =
      patchState ((program base).evalInst instructions[7]! s) a b
    rw [branch_result, branch_result]
    have reg : (patchState s a b).readReg64 .x8 = s.readReg64 .x8 := rfl
    rw [reg]
    split <;> rfl
  · have left : (s.sp + 16#64, 8, false) ∈ (observed s instructions[8]!).2 := List.mem_cons_self
    have right : (s.sp + 16#64 + 8#64, 8, false) ∈ (observed s instructions[8]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have r0 := grant.1 _ _ _ left
    have r1 := grant.1 _ _ _ right
    have away0 := safe.2 _ _ _ left
    have away1 := safe.2 _ _ _ right
    change (program base).evalInst instructions[8]! (patchState s a b) =
      patchState ((program base).evalInst instructions[8]! s) a b
    rw [load_buffers base (patchState s a b) aligned (word_read s _ a b away0 r0)
      (word_read s _ a b away1 r1), load_buffers base s aligned r0 r1]
    let p := patchState s a b
    let read0 := (s.mem.write8 a b).read64 (s.sp + 16#64)
    let read1 := (s.mem.write8 a b).read64 (s.sp + 16#64 + 8#64)
    change ((p.writeReg64 .x0 read0).writeReg64 .x1 read1).advancePC = _
    dsimp only [read0, read1]
    rw [read64_patch _ _ _ _ (fun k eq => away0 ⟨k.val, k.isLt, eq.symm⟩),
      read64_patch _ _ _ _ (fun k eq => away1 ⟨k.val, k.isLt, eq.symm⟩)]
    rfl
  · change (program base).evalInst instructions[9]! (patchState s a b) =
      patchState ((program base).evalInst instructions[9]! s) a b
    rw [eval_address, eval_address]
    rfl
  · have member : (s.readReg64 .x8 + 144#64, 8, false) ∈
        (observed s instructions[10]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    change (program base).evalInst instructions[10]! (patchState s a b) =
      patchState ((program base).evalInst instructions[10]! s) a b
    rw [load_inflight base (patchState s a b) (word_read s _ a b avoid original),
      load_inflight base s original]
    let p := (s.readReg64 .x8 + 144#64)
    change ((patchState s a b).writeReg64 .x9 ((s.mem.write8 a b).read64 p)).advancePC = _
    rw [read64_patch _ _ _ _ (fun k eq => avoid ⟨k.val, k.isLt, eq.symm⟩)]
    rfl
  · have member : (s.readReg64 .x1 + 24#64, 8, false) ∈
        (observed s instructions[11]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    change (program base).evalInst instructions[11]! (patchState s a b) =
      patchState ((program base).evalInst instructions[11]! s) a b
    rw [load_count base (patchState s a b) (word_read s _ a b avoid original),
      load_count base s original]
    let p := (s.readReg64 .x1 + 24#64)
    change ((patchState s a b).writeReg64 .x10 ((s.mem.write8 a b).read64 p)).advancePC = _
    rw [read64_patch _ _ _ _ (fun k eq => avoid ⟨k.val, k.isLt, eq.symm⟩)]
    rfl
  · change (program base).evalInst instructions[12]! (patchState s a b) =
      patchState ((program base).evalInst instructions[12]! s) a b
    rw [eval_compare, eval_compare]
    rfl
  · change (program base).evalInst instructions[13]! (patchState s a b) =
      patchState ((program base).evalInst instructions[13]! s) a b
    rw [eval_select, eval_select]
    rfl
  · change (program base).evalInst instructions[14]! (patchState s a b) =
      patchState ((program base).evalInst instructions[14]! s) a b
    rw [eval_subtract, eval_subtract]
    rfl
  · have member : (s.readReg64 .x8 + 144#64, 8, true) ∈
        (observed s instructions[15]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    change (program base).evalInst instructions[15]! (patchState s a b) =
      patchState ((program base).evalInst instructions[15]! s) a b
    rw [store_inflight base (patchState s a b) (word_write s _ a b original),
      store_inflight base s original]
    change (s.setMem ((s.mem.write8 a b).write64 (s.readReg64 .x8 + 144#64) (s.readReg64 .x9))).advancePC = _
    rw [write64_commute_patch _ _ _ _ _ (fun k eq => avoid ⟨k.val, k.isLt, eq⟩)]
    rfl
  · rfl
  · rfl
  · rfl
  · have left : (s.sp, 8, false) ∈ (observed s instructions[19]!).2 := List.mem_cons_self
    have right : (s.sp + 8#64, 8, false) ∈ (observed s instructions[19]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have r0 := grant.1 _ _ _ left
    have r1 := grant.1 _ _ _ right
    have away0 := safe.2 _ _ _ left
    have away1 := safe.2 _ _ _ right
    change (program base).evalInst instructions[19]! (patchState s a b) =
      patchState ((program base).evalInst instructions[19]! s) a b
    rw [restore_pair base (patchState s a b) aligned (word_read s _ a b away0 r0)
      (word_read s _ a b away1 r1), restore_pair base s aligned r0 r1]
    let p := patchState s a b
    let read0 := (s.mem.write8 a b).read64 (s.sp)
    let read1 := (s.mem.write8 a b).read64 (s.sp + 8#64)
    change (((p.writeReg64 .sp (s.sp + 48#64)).writeReg64 .x29 read0).writeReg64 .lr read1).advancePC = _
    dsimp only [read0, read1]
    rw [read64_patch _ _ _ _ (fun k eq => away0 ⟨k.val, k.isLt, eq.symm⟩),
      read64_patch _ _ _ _ (fun k eq => away1 ⟨k.val, k.isLt, eq.symm⟩)]
    rfl
  · rfl

theorem Step.patch {base : Word} {s t : State} {event : Access}
    (step : Step base s t event) (a : Word) (b : BitVec 8) (safe : PeerSafe event a) :
    Step base (patchState s a b) (patchState t a b) event := by
  cases step with
  | caller i live pc fetched grant =>
    have code : ¬ Span s.pc 4 a := by simpa only [observed_pc] using safe.1
    have moved := Step.caller (s := patchState s a b) i live pc ((fetch_patch code).trans fetched)
      (grants_patch s a b _ grant safe (widths_at s i))
    rw [instruction_patch base s i a b grant safe, observed_patch] at moved
    exact moved
  | callee step => exact .callee (step.patch a b safe)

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

end Libp2p.OnSent.ARM64
