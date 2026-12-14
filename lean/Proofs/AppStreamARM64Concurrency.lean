import Proofs.AppStreamARM64Finish
import Proofs.StreamARM64Concurrency
import Proofs.SlotARM64Concurrency

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)
open Slot.ARM64 (x2 x3 x4 x5)

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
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
    change (p,n,w) ∈ (observed (patchState s a b) inst).2 at member
    rw [observed_patch] at member
    have width := widths p n w member
    subst n
    have allowed := grant.1 p 8 w member
    cases w
    · exact word_read s p a b (safe.2 p 8 false member) allowed
    · exact word_write s p a b allowed
  · cases inst <;> try exact grant.2
    all_goals split <;> exact grant.2

private theorem widths_at (s : State) (i : Fin 19) :
    ∀ p n w, (p, n, w) ∈ (observed s instructions[i.val]!).2 → n = 8 := by
  have sites : ∀ j : Fin 19, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
      j = 16 ∨ j = 17 ∨ j = 18 := by decide +kernel
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro p n w h
  · change (p, n, w) ∈ [(s.sp + 18446744073709551568#64, 8, true), (s.sp + 18446744073709551568#64 + 8#64, 8, true)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, eq, _⟩ | ⟨_, eq, _⟩ <;> exact eq
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp + 16, 8, true), (s.sp + 16 + 8#64, 8, true)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, eq, _⟩ | ⟨_, eq, _⟩ <;> exact eq
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp + 16, 8, false), (s.sp + 16 + 8#64, 8, false)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, eq, _⟩ | ⟨_, eq, _⟩ <;> exact eq
  · change (p, n, w) ∈ [(s.sp + 32, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.readReg64 x3 + 32, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.readReg64 x3 + 24, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.readReg64 x4 + 0, 8, true)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp, 8, false), (s.sp + 8#64, 8, false)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, eq, _⟩ | ⟨_, eq, _⟩ <;> exact eq
  · change (p, n, w) ∈ [] at h
    exact (List.not_mem_nil h).elim

omit placement in
private theorem load_patch (s : State) (p a : Val) (b : BitVec 8) (dst : Reg)
    (away : ¬ Span p 8 a) :
    Handle.ARM64.load (patchState s a b) dst p = patchState (Handle.ARM64.load s dst p) a b := by
  unfold Handle.ARM64.load
  change ((s.setMem (s.mem.write8 a b)).writeReg64 dst ((s.mem.write8 a b).read64 p)).advancePC = _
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

private theorem instruction_patch (base : Val) (s : State) (i : Fin 19)
    (a : Val) (b : BitVec 8) (grant : granted s instructions[i.val]!)
    (safe : PeerSafe (observed s instructions[i.val]!) a) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have sites : ∀ j : Fin 19, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
      j = 16 ∨ j = 17 ∨ j = 18 := by decide +kernel
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have left : (frame s, 8, true) ∈ (observed s instructions[0]!).2 := List.mem_cons_self
    have right : (frame s + 8#64, 8, true) ∈ (observed s instructions[0]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst instructions[0]! (patchState s a b) =
      patchState ((program base).evalInst instructions[0]! s) a b
    have w0 := grant.1 _ _ _ left
    have w1 := grant.1 _ _ _ right
    have same (t : State) : (program base).evalInst instructions[0]! t =
        (Stream.ARM64.program base).evalInst Stream.ARM64.instructions[0]! t := by
      have here : instructions[0]! = .stp .W64 .x29 .lr (.PreIndex .sp (-48)) := rfl
      have there : Stream.ARM64.instructions[0]! = .stp .W64 .x29 .lr (.PreIndex .sp (-48)) := rfl
      simp only [here, there, Program.evalInst, program, Stream.ARM64.program, Program.ofWords]
    rw [same, same, Stream.ARM64.initial_spill base (patchState s a b) aligned (word_write s _ a b w0) (word_write s _ a b w1),
      Stream.ARM64.initial_spill base s aligned w0 w1]
    let m := s.mem
    let p := frame s
    change (((s.setMem (((m.write8 a b).write64 p (s.readReg64 .x29)).write64 (p + 8#64)
      (s.readReg64 .lr))).writeReg64 .sp p).advancePC) = _
    rw [pair_store m p a _ _ b (safe.2 _ _ _ left) (safe.2 _ _ _ right)]
    exact stack_set_patch s _ p a b
  · rfl
  · have left : (s.sp + 16, 8, true) ∈ (observed s instructions[2]!).2 := List.mem_cons_self
    have right : (s.sp + 16 + 8#64, 8, true) ∈ (observed s instructions[2]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ _ _ left
    have w1 := grant.1 _ _ _ right
    have spill (q : State) (align : q.spAligned = true)
        (g0 : q.mem.canWrite (q.sp + 16) 8 = true)
        (g1 : q.mem.canWrite (q.sp + 16 + 8#64) 8 = true) :
        (program base).evalInst instructions[2]! q =
        (q.setMem ((q.mem.write64 (q.sp + 16) (q.readReg64 .x0)).write64
          (q.sp + 16 + 8#64) (q.readReg64 x2))).advancePC := by
      change (program base).evalInst (.stp .W64 .x0 x2 (.Offset .sp 16)) q = _
      simp only [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, AddrMode.baseReg,
        checkRegSPAligned, align, evalAddrMode, MemWidth.bytes, State.readReg64, g0, g1, Memory.writeSized, Bool.not_true, Bool.and_self, Bool.false_eq_true, if_false]
    change (program base).evalInst instructions[2]! (patchState s a b) =
      patchState ((program base).evalInst instructions[2]! s) a b
    have g0 : (patchState s a b).mem.canWrite ((patchState s a b).sp + 16) 8 = true := word_write s (s.sp + 16) a b w0
    have g1 : (patchState s a b).mem.canWrite ((patchState s a b).sp + 16 + 8#64) 8 = true := word_write s (s.sp + 16 + 8#64) a b w1
    rw [spill (patchState s a b) aligned g0 g1, spill s aligned w0 w1]
    exact congrArg (fun m => (s.setMem m).advancePC)
      (pair_store s.mem (s.sp + 16) a (s.readReg64 .x0) (s.readReg64 x2) b
        (safe.2 _ _ _ left) (safe.2 _ _ _ right))
  · rfl
  · rfl
  · have left : (s.sp + 16, 8, false) ∈ (observed s instructions[5]!).2 := List.mem_cons_self
    have right : (s.sp + 16 + 8#64, 8, false) ∈ (observed s instructions[5]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have r0 := grant.1 _ _ _ left
    have r1 := grant.1 _ _ _ right
    have a0 := safe.2 _ _ _ left
    have a1 := safe.2 _ _ _ right
    change (program base).evalInst (.ldp .W64 false x3 x4 (.Offset .sp 16)) (patchState s a b) =
      patchState ((program base).evalInst (.ldp .W64 false x3 x4 (.Offset .sp 16)) s) a b
    have g0 : (patchState s a b).mem.canRead ((patchState s a b).sp + 16) 8 = true := word_read s (s.sp + 16) a b a0 r0
    have g1 : (patchState s a b).mem.canRead ((patchState s a b).sp + 16 + 8#64) 8 = true := word_read s (s.sp + 16 + 8#64) a b a1 r1
    rw [pairLoad _ (patchState s a b) x3 x4 16 aligned g0 g1,
      pairLoad _ s x3 x4 16 aligned r0 r1]
    change (((s.setMem (s.mem.write8 a b)).writeReg64 x3 ((s.mem.write8 a b).read64 (s.sp + 16))).writeReg64
      x4 ((s.mem.write8 a b).read64 (s.sp + 16 + 8#64))).advancePC = _
    rw [read64_patch _ _ _ _ (fun i eq => a0 ⟨i.val, i.isLt, eq.symm⟩),
      read64_patch _ _ _ _ (fun i eq => a1 ⟨i.val, i.isLt, eq.symm⟩)]
    rfl
  · have member : (s.sp + 32, 8, false) ∈ (observed s instructions[6]!).2 := List.mem_cons_self
    have allowed := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    change (program base).evalInst (.ldr .W64 .X64 false x5 (.Offset .sp 32)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false x5 (.Offset .sp 32)) s) a b
    rw [stackLoad _ (patchState s a b) x5 32 (grant.2 rfl) (word_read s _ a b avoid allowed),
      stackLoad _ s x5 32 (grant.2 rfl) allowed]
    exact load_patch s (s.sp + 32) a b x5 avoid
  · change (program base).evalInst (.cbz .W64 false x5 32) _ =
      patchState ((program base).evalInst (.cbz .W64 false x5 32) s) a b
    rw [zeroBranch, zeroBranch]
    change (if s.readReg64 x5 = 0 then (patchState s a b).setPC (s.pc + 32) else
      (patchState s a b).advancePC) = _
    split <;> rename_i h <;> (try simp only [h, if_true, if_false]) <;> rfl
  · rfl
  · have member : (s.readReg64 x3 + 32, 8, false) ∈ (observed s instructions[9]!).2 := List.mem_cons_self
    have allowed := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    change (program base).evalInst (.ldr .W64 .X64 false x6 (.Offset x3 32)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false x6 (.Offset x3 32)) s) a b
    rw [wordLoad _ (patchState s a b) x6 32 (word_read s _ a b avoid allowed),
      wordLoad _ s x6 32 allowed]
    exact load_patch s (s.readReg64 x3 + 32) a b x6 avoid
  · rfl
  · change (if !s.pstate.z then (patchState s a b).setPC (s.pc + 12) else
      (patchState s a b).advancePC) =
      patchState (if !s.pstate.z then s.setPC (s.pc + 12) else s.advancePC) a b
    cases s.pstate.z <;> rfl
  · have member : (s.readReg64 x3 + 24, 8, false) ∈ (observed s instructions[12]!).2 := List.mem_cons_self
    have allowed := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    change (program base).evalInst (.ldr .W64 .X64 false x6 (.Offset x3 24)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false x6 (.Offset x3 24)) s) a b
    rw [wordLoad _ (patchState s a b) x6 24 (word_read s _ a b avoid allowed),
      wordLoad _ s x6 24 allowed]
    exact load_patch s (s.readReg64 x3 + 24) a b x6 avoid
  · change (program base).evalInst (.tbz .W32 true x6 7 8) _ =
      patchState ((program base).evalInst (.tbz .W32 true x6 7 8) s) a b
    rw [reportBranch, reportBranch]
    change (if reported (s.readReg64 x6) then (patchState s a b).setPC (s.pc + 8) else
      (patchState s a b).advancePC) = _
    split <;> rename_i h <;> (try simp only [h, if_true, if_false]) <;> rfl
  · rfl
  · have member : (s.readReg64 x4, 8, true) ∈ (observed s instructions[15]!).2 := by
      change (s.readReg64 x4, 8, true) ∈ [(s.readReg64 x4 + 0#64, 8, true)]
      rw [BitVec.add_zero]
      exact List.mem_cons_self
    have w := grant.1 _ _ _ member
    change (program base).evalInst (.str .X64 x5 (.Offset x4 0)) _ =
      patchState ((program base).evalInst (.str .X64 x5 (.Offset x4 0)) s) a b
    rw [outputWrite _ _ (word_write s _ a b w), outputWrite _ _ w]
    exact store_patch s _ _ a b (safe.2 _ _ _ member)
  · rfl
  · have left : (s.sp, 8, false) ∈ (observed s instructions[17]!).2 := List.mem_cons_self
    have right : (s.sp + 8#64, 8, false) ∈ (observed s instructions[17]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have avoidLeft := safe.2 _ _ _ left
    have avoidRight := safe.2 _ _ _ right
    have r0 := grant.1 _ _ _ left
    have r1 := grant.1 _ _ _ right
    change (program base).evalInst instructions[17]! (patchState s a b) =
      patchState ((program base).evalInst instructions[17]! s) a b
    have same (t : State) : (program base).evalInst instructions[17]! t =
        (Stream.ARM64.program base).evalInst Stream.ARM64.instructions[11]! t := by
      have here : instructions[17]! = .ldp .W64 false .x29 .lr (.PostIndex .sp 48) := rfl
      have there : Stream.ARM64.instructions[11]! = .ldp .W64 false .x29 .lr (.PostIndex .sp 48) := rfl
      simp only [here, there, Program.evalInst, program, Stream.ARM64.program, Program.ofWords]
    rw [same, same, Stream.ARM64.restore_return base (patchState s a b) aligned (word_read s _ a b avoidLeft r0) (word_read s _ a b avoidRight r1),
      Stream.ARM64.restore_return base s aligned r0 r1]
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
  | app i live pc fetched grant =>
    have code : ¬ Span s.pc 4 a := by simpa only [observed_pc] using safe.1
    have moved := Step.app (s := patchState s a b) (base := base) i live pc ((fetch_patch code).trans fetched)
      (grants_patch s a b _ grant safe (widths_at s i))
    rw [instruction_patch base s i a b grant safe, observed_patch] at moved
    exact moved
  | stream innerStep => exact .stream (innerStep.patch a b safe)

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

end Libp2p.AppStream.ARM64
