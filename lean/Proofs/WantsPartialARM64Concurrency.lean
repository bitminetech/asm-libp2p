import Proofs.WantsPartialARM64Properties
import Proofs.PartialFlagsARM64Schedule
import Proofs.TopicAtARM64Concurrency

namespace Libp2p.WantsPartial.ARM64

open Arm64
open MplexHeader (Span subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def PeerSafe (event : Access) (address : Addr) : Prop :=
  ¬ Span event.1 4 address ∧
    ∀ p n w, (p, n, w) ∈ event.2 → ¬ Span p n address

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


private theorem sites (i : Fin 21) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by
  revert i
  decide +kernel

private theorem widths (s : State) (i : Fin 21) :
    ∀ p n w, (p, n, w) ∈ (observed s instructions[i.val]!).2 → n = 8 := by
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro p n w h
  · change (p, n, w) ∈ [(s.sp + 18446744073709551552#64, 8, true), (s.sp + 18446744073709551552#64 + 8#64, 8, true)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    exact h.elim (fun x => x.2.1) (fun x => x.2.1)
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp + 16#64, 8, true), (s.sp + 16#64 + 8#64, 8, true)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    exact h.elim (fun x => x.2.1) (fun x => x.2.1)
  · change (p, n, w) ∈ [(s.sp + 32#64, 8, true)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · exact (List.not_mem_nil h).elim
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp + 16#64, 8, false), (s.sp + 16#64 + 8#64, 8, false)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    exact h.elim (fun x => x.2.1) (fun x => x.2.1)
  · exact (List.not_mem_nil h).elim
  · exact (List.not_mem_nil h).elim
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp + 16#64, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [(s.sp + 40#64, 8, false), (s.sp + 40#64 + 8#64, 8, false)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    exact h.elim (fun x => x.2.1) (fun x => x.2.1)
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.readReg64 x3 + 8#64, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · exact (List.not_mem_nil h).elim
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp + 32#64, 8, false)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · change (p, n, w) ∈ [(s.readReg64 x2 + 0#64, 8, true)] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact h.2.1
  · exact (List.not_mem_nil h).elim
  · change (p, n, w) ∈ [(s.sp, 8, false), (s.sp + 8#64, 8, false)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    exact h.elim (fun x => x.2.1) (fun x => x.2.1)
  · exact (List.not_mem_nil h).elim

private theorem patchStore (s : State) (m : Memory) (a : Addr) (b : BitVec 8) :
    patchState (s.setMem m).advancePC a b = (s.setMem (m.write8 a b)).advancePC := rfl

private theorem patchStoreFrame (s : State) (m : Memory) (sp a : Addr) (b : BitVec 8) :
    patchState ((s.setMem m).writeReg64 .sp sp).advancePC a b =
      ((s.setMem (m.write8 a b)).writeReg64 .sp sp).advancePC := rfl

private theorem wrapper_patch (base : Addr) (s : State) (i : Fin 21)
    (a : Addr) (b : BitVec 8) (grant : granted s instructions[i.val]!)
    (safe : PeerSafe (observed s instructions[i.val]!) a) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let p := s.sp + 18446744073709551552#64
    have h0 : (p, 8, true) ∈ (observed s instructions[0]!).2 := .head _
    have g0 := grant.1 _ _ _ h0
    change s.mem.canWrite p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have h1 : (p + 8#64, 8, true) ∈ (observed s instructions[0]!).2 :=
      .tail _ (.head _)
    have g1 := grant.1 _ _ _ h1
    change s.mem.canWrite (p + 8#64) 8 = true at g1
    have apart1 := safe.2 _ _ _ h1
    have aligned : s.spAligned = true := grant.2 rfl
    have alignedWord : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
    have moved0 : (patchState s a b).mem.canWrite p 8 = true := word_write s p a b g0
    have moved1 : (patchState s a b).mem.canWrite (p + 8#64) 8 = true := word_write s (p + 8#64) a b g1
    dsimp only [patchState, State.setMem] at moved0 moved1
    dsimp only [p, x2, x3, State.readReg64] at g0 g1 moved0 moved1
    change (program base).evalInst (.stp .W64 .x29 .lr (.PreIndex .sp 18446744073709551552#64)) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 .x29 .lr (.PreIndex .sp 18446744073709551552#64)) s) a b
    have original : (program base).evalInst (.stp .W64 .x29 .lr (.PreIndex .sp 18446744073709551552#64)) s = ((s.setMem ((s.mem.write64 p (s.readReg64 .x29)).write64 (p + 8#64) (s.readReg64 .lr))).writeReg64 .sp p).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, g0, g1, p]
    have patched : (program base).evalInst (.stp .W64 .x29 .lr (.PreIndex .sp 18446744073709551552#64)) (patchState s a b) =
        ((s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 .x29)).write64 (p + 8#64) (s.readReg64 .lr))).writeReg64 .sp p).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, moved0, moved1, p]
    rw [original, patched]
    rw [patchStoreFrame]
    exact congrArg (fun m : Memory => ((s.setMem m).writeReg64 .sp p).advancePC)
      (pair_store s.mem p a _ _ b apart0 apart1)
  · change (program base).evalInst instructions[1]! (patchState s a b) =
      patchState ((program base).evalInst instructions[1]! s) a b
    rfl
  · let p := s.sp + 16#64
    have h0 : (p, 8, true) ∈ (observed s instructions[2]!).2 := .head _
    have g0 := grant.1 _ _ _ h0
    change s.mem.canWrite p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have h1 : (p + 8#64, 8, true) ∈ (observed s instructions[2]!).2 :=
      .tail _ (.head _)
    have g1 := grant.1 _ _ _ h1
    change s.mem.canWrite (p + 8#64) 8 = true at g1
    have apart1 := safe.2 _ _ _ h1
    have aligned : s.spAligned = true := grant.2 rfl
    have alignedWord : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
    have moved0 : (patchState s a b).mem.canWrite p 8 = true := word_write s p a b g0
    have moved1 : (patchState s a b).mem.canWrite (p + 8#64) 8 = true := word_write s (p + 8#64) a b g1
    dsimp only [patchState, State.setMem] at moved0 moved1
    dsimp only [p, x2, x3, State.readReg64] at g0 g1 moved0 moved1
    change (program base).evalInst (.stp .W64 .x0 x1 (.Offset .sp 16#64)) (patchState s a b) =
      patchState ((program base).evalInst (.stp .W64 .x0 x1 (.Offset .sp 16#64)) s) a b
    have original : (program base).evalInst (.stp .W64 .x0 x1 (.Offset .sp 16#64)) s = (s.setMem ((s.mem.write64 p (s.readReg64 .x0)).write64 (p + 8#64) (s.readReg64 x1))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, g0, g1, p]
    have patched : (program base).evalInst (.stp .W64 .x0 x1 (.Offset .sp 16#64)) (patchState s a b) =
        (s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 .x0)).write64 (p + 8#64) (s.readReg64 x1))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, moved0, moved1, p]
    rw [original, patched]
    rw [patchStore]
    exact congrArg (fun m : Memory => (s.setMem m).advancePC)
      (pair_store s.mem p a _ _ b apart0 apart1)
  · let p := s.sp + 32#64
    have h0 : (p, 8, true) ∈ (observed s instructions[3]!).2 := .head _
    have g0 := grant.1 _ _ _ h0
    change s.mem.canWrite p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have aligned : s.spAligned = true := grant.2 rfl
    have alignedWord : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
    have moved0 : (patchState s a b).mem.canWrite p 8 = true := word_write s p a b g0
    dsimp only [patchState, State.setMem] at moved0
    dsimp only [p, x2, x3, State.readReg64] at g0 moved0
    change (program base).evalInst (.str .X64 x2 (.Offset .sp 32#64)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 x2 (.Offset .sp 32#64)) s) a b
    have original : (program base).evalInst (.str .X64 x2 (.Offset .sp 32#64)) s = (s.setMem (s.mem.write64 p (s.readReg64 x2))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, g0, p]
    have patched : (program base).evalInst (.str .X64 x2 (.Offset .sp 32#64)) (patchState s a b) =
        (s.setMem ((s.mem.write8 a b).write64 p (s.readReg64 x2))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, moved0, p]
    rw [original, patched]
    rw [patchStore]
    exact congrArg (fun m : Memory => (s.setMem m).advancePC)
      (write64_commute_patch s.mem p a _ b (fun i hit => apart0 ⟨i.val, i.isLt, hit⟩))
  · change (program base).evalInst instructions[4]! (patchState s a b) =
      patchState ((program base).evalInst instructions[4]! s) a b
    rfl
  · change (program base).evalInst instructions[5]! (patchState s a b) =
      patchState ((program base).evalInst instructions[5]! s) a b
    rfl
  · let p := s.sp + 16#64
    have h0 : (p, 8, false) ∈ (observed s instructions[6]!).2 := .head _
    have g0 := grant.1 _ _ _ h0
    change s.mem.canRead p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have h1 : (p + 8#64, 8, false) ∈ (observed s instructions[6]!).2 :=
      .tail _ (.head _)
    have g1 := grant.1 _ _ _ h1
    change s.mem.canRead (p + 8#64) 8 = true at g1
    have apart1 := safe.2 _ _ _ h1
    have aligned : s.spAligned = true := grant.2 rfl
    have alignedWord : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
    have moved0 : (patchState s a b).mem.canRead p 8 = true := word_read s p a b apart0 g0
    have moved1 : (patchState s a b).mem.canRead (p + 8#64) 8 = true := word_read s (p + 8#64) a b apart1 g1
    dsimp only [patchState, State.setMem] at moved0 moved1
    dsimp only [p, x2, x3, State.readReg64] at g0 g1 moved0 moved1
    change (program base).evalInst (.ldp .W64 false .x0 x1 (.Offset .sp 16#64)) (patchState s a b) =
      patchState ((program base).evalInst (.ldp .W64 false .x0 x1 (.Offset .sp 16#64)) s) a b
    have original : (program base).evalInst (.ldp .W64 false .x0 x1 (.Offset .sp 16#64)) s = ((s.writeReg64 .x0 (s.mem.read64 p)).writeReg64 x1 (s.mem.read64 (p + 8#64))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, g0, g1, p]
    have patched : (program base).evalInst (.ldp .W64 false .x0 x1 (.Offset .sp 16#64)) (patchState s a b) =
        (((patchState s a b).writeReg64 .x0 ((s.mem.write8 a b).read64 p)).writeReg64 x1 ((s.mem.write8 a b).read64 (p + 8#64))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, moved0, moved1, p]
    rw [original, patched]
    change _ = _
    simp only [patchState, State.setMem]
    rw [read64_patch s.mem p a b (fun i hit => apart0 ⟨i.val, i.isLt, hit.symm⟩)]
    rw [read64_patch s.mem (p + 8#64) a b (fun i hit => apart1 ⟨i.val, i.isLt, hit.symm⟩)]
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
  · let p := s.sp + 16#64
    have h0 : (p, 8, false) ∈ (observed s instructions[10]!).2 := .head _
    have g0 := grant.1 _ _ _ h0
    change s.mem.canRead p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have aligned : s.spAligned = true := grant.2 rfl
    have alignedWord : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
    have moved0 : (patchState s a b).mem.canRead p 8 = true := word_read s p a b apart0 g0
    dsimp only [patchState, State.setMem] at moved0
    dsimp only [p, x2, x3, State.readReg64] at g0 moved0
    change (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset .sp 16#64)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false x3 (.Offset .sp 16#64)) s) a b
    have original : (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset .sp 16#64)) s = (s.writeReg64 x3 (s.mem.read64 p)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, g0, p]
    have patched : (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset .sp 16#64)) (patchState s a b) =
        ((patchState s a b).writeReg64 x3 ((s.mem.write8 a b).read64 p)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, moved0, p]
    rw [original, patched]
    change _ = _
    simp only [patchState, State.setMem]
    rw [read64_patch s.mem p a b (fun i hit => apart0 ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · let p := s.sp + 40#64
    have h0 : (p, 8, false) ∈ (observed s instructions[11]!).2 := .head _
    have g0 := grant.1 _ _ _ h0
    change s.mem.canRead p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have h1 : (p + 8#64, 8, false) ∈ (observed s instructions[11]!).2 :=
      .tail _ (.head _)
    have g1 := grant.1 _ _ _ h1
    change s.mem.canRead (p + 8#64) 8 = true at g1
    have apart1 := safe.2 _ _ _ h1
    have aligned : s.spAligned = true := grant.2 rfl
    have alignedWord : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
    have moved0 : (patchState s a b).mem.canRead p 8 = true := word_read s p a b apart0 g0
    have moved1 : (patchState s a b).mem.canRead (p + 8#64) 8 = true := word_read s (p + 8#64) a b apart1 g1
    dsimp only [patchState, State.setMem] at moved0 moved1
    dsimp only [p, x2, x3, State.readReg64] at g0 g1 moved0 moved1
    change (program base).evalInst (.ldp .W64 false x4 x5 (.Offset .sp 40#64)) (patchState s a b) =
      patchState ((program base).evalInst (.ldp .W64 false x4 x5 (.Offset .sp 40#64)) s) a b
    have original : (program base).evalInst (.ldp .W64 false x4 x5 (.Offset .sp 40#64)) s = ((s.writeReg64 x4 (s.mem.read64 p)).writeReg64 x5 (s.mem.read64 (p + 8#64))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, g0, g1, p]
    have patched : (program base).evalInst (.ldp .W64 false x4 x5 (.Offset .sp 40#64)) (patchState s a b) =
        (((patchState s a b).writeReg64 x4 ((s.mem.write8 a b).read64 p)).writeReg64 x5 ((s.mem.write8 a b).read64 (p + 8#64))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, moved0, moved1, p]
    rw [original, patched]
    change _ = _
    simp only [patchState, State.setMem]
    rw [read64_patch s.mem p a b (fun i hit => apart0 ⟨i.val, i.isLt, hit.symm⟩)]
    rw [read64_patch s.mem (p + 8#64) a b (fun i hit => apart1 ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · change (program base).evalInst instructions[12]! (patchState s a b) =
      patchState ((program base).evalInst instructions[12]! s) a b
    rfl
  · let p := s.readReg64 x3 + 8#64
    have h0 : (p, 8, false) ∈ (observed s instructions[13]!).2 := .head _
    have g0 := grant.1 _ _ _ h0
    change s.mem.canRead p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have moved0 : (patchState s a b).mem.canRead p 8 = true := word_read s p a b apart0 g0
    dsimp only [patchState, State.setMem] at moved0
    dsimp only [p, x2, x3, State.readReg64] at g0 moved0
    change s.mem.canRead (s.regs.read 3#5 + 8#64) 8 = true at g0
    change (s.mem.write8 a b).canRead (s.regs.read 3#5 + 8#64) 8 = true at moved0
    change (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset x3 8#64)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false x3 (.Offset x3 8#64)) s) a b
    have original : (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset x3 8#64)) s = (s.writeReg64 x3 (s.mem.read64 p)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, g0, p]
    have patched : (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset x3 8#64)) (patchState s a b) =
        ((patchState s a b).writeReg64 x3 ((s.mem.write8 a b).read64 p)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, moved0, p]
    rw [original, patched]
    change _ = _
    simp only [patchState, State.setMem]
    rw [read64_patch s.mem p a b (fun i hit => apart0 ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · change (program base).evalInst instructions[14]! (patchState s a b) =
      patchState ((program base).evalInst instructions[14]! s) a b
    rfl
  · change (program base).evalInst instructions[15]! (patchState s a b) =
      patchState ((program base).evalInst instructions[15]! s) a b
    rfl
  · let p := s.sp + 32#64
    have h0 : (p, 8, false) ∈ (observed s instructions[16]!).2 := .head _
    have g0 := grant.1 _ _ _ h0
    change s.mem.canRead p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have aligned : s.spAligned = true := grant.2 rfl
    have alignedWord : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
    have moved0 : (patchState s a b).mem.canRead p 8 = true := word_read s p a b apart0 g0
    dsimp only [patchState, State.setMem] at moved0
    dsimp only [p, x2, x3, State.readReg64] at g0 moved0
    change (program base).evalInst (.ldr .W64 .X64 false x2 (.Offset .sp 32#64)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false x2 (.Offset .sp 32#64)) s) a b
    have original : (program base).evalInst (.ldr .W64 .X64 false x2 (.Offset .sp 32#64)) s = (s.writeReg64 x2 (s.mem.read64 p)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, g0, p]
    have patched : (program base).evalInst (.ldr .W64 .X64 false x2 (.Offset .sp 32#64)) (patchState s a b) =
        ((patchState s a b).writeReg64 x2 ((s.mem.write8 a b).read64 p)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, moved0, p]
    rw [original, patched]
    change _ = _
    simp only [patchState, State.setMem]
    rw [read64_patch s.mem p a b (fun i hit => apart0 ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · let p := s.readReg64 x2
    have h0 : (p, 8, true) ∈ (observed s instructions[17]!).2 := by
      change (p, 8, true) ∈ [(p + 0#64, 8, true)]
      simp only [BitVec.add_zero, List.mem_singleton]
    have g0 := grant.1 _ _ _ h0
    change s.mem.canWrite p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have moved0 : (patchState s a b).mem.canWrite p 8 = true := word_write s p a b g0
    dsimp only [patchState, State.setMem] at moved0
    dsimp only [p, x2, x3, State.readReg64] at g0 moved0
    change s.mem.canWrite (s.regs.read 2#5) 8 = true at g0
    change (s.mem.write8 a b).canWrite (s.regs.read 2#5) 8 = true at moved0
    change (program base).evalInst (.str .X64 x3 (.Offset x2 0#64)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 x3 (.Offset x2 0#64)) s) a b
    have original : (program base).evalInst (.str .X64 x3 (.Offset x2 0#64)) s = (s.setMem (s.mem.write64 p (s.readReg64 x3))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, g0, p]
    have patched : (program base).evalInst (.str .X64 x3 (.Offset x2 0#64)) (patchState s a b) =
        (s.setMem ((s.mem.write8 a b).write64 p (s.readReg64 x3))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, moved0, p]
    rw [original, patched]
    rw [patchStore]
    exact congrArg (fun m : Memory => (s.setMem m).advancePC)
      (write64_commute_patch s.mem p a _ b (fun i hit => apart0 ⟨i.val, i.isLt, hit⟩))
  · change (program base).evalInst instructions[18]! (patchState s a b) =
      patchState ((program base).evalInst instructions[18]! s) a b
    rfl
  · let p := s.sp
    have h0 : (p, 8, false) ∈ (observed s instructions[19]!).2 := .head _
    have g0 := grant.1 _ _ _ h0
    change s.mem.canRead p 8 = true at g0
    have apart0 := safe.2 _ _ _ h0
    have h1 : (p + 8#64, 8, false) ∈ (observed s instructions[19]!).2 :=
      .tail _ (.head _)
    have g1 := grant.1 _ _ _ h1
    change s.mem.canRead (p + 8#64) 8 = true at g1
    have apart1 := safe.2 _ _ _ h1
    have aligned : s.spAligned = true := grant.2 rfl
    have alignedWord : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
    have moved0 : (patchState s a b).mem.canRead p 8 = true := word_read s p a b apart0 g0
    have moved1 : (patchState s a b).mem.canRead (p + 8#64) 8 = true := word_read s (p + 8#64) a b apart1 g1
    dsimp only [patchState, State.setMem] at moved0 moved1
    dsimp only [p, x2, x3, State.readReg64] at g0 g1 moved0 moved1
    change (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 64#64)) (patchState s a b) =
      patchState ((program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 64#64)) s) a b
    have original : (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 64#64)) s = (((s.writeReg64 .sp (s.sp + 64#64)).writeReg64 .x29 (s.mem.read64 p)).writeReg64 .lr (s.mem.read64 (p + 8#64))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, g0, g1, p]
    have patched : (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 64#64)) (patchState s a b) =
        ((((patchState s a b).writeReg64 .sp (s.sp + 64#64)).writeReg64 .x29 ((s.mem.write8 a b).read64 p)).writeReg64 .lr ((s.mem.write8 a b).read64 (p + 8#64))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, execLdr, evalAddrMode,
        checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
        Memory.readSized, Memory.writeSized, State.writeReg, MemWidth.bytes, x2, x3, patchState, State.setMem, State.spAligned, alignedWord, moved0, moved1, p]
    rw [original, patched]
    change _ = _
    simp only [patchState, State.setMem]
    rw [read64_patch s.mem p a b (fun i hit => apart0 ⟨i.val, i.isLt, hit.symm⟩)]
    rw [read64_patch s.mem (p + 8#64) a b (fun i hit => apart1 ⟨i.val, i.isLt, hit.symm⟩)]
    rfl
  · change (program base).evalInst instructions[20]! (patchState s a b) =
      patchState ((program base).evalInst instructions[20]! s) a b
    rfl


theorem Step.patch {base : Addr} {s t : State} {event : Access}
    (step : Step base s t event) (a : Addr) (b : BitVec 8) (safe : PeerSafe event a) :
    Step base (patchState s a b) (patchState t a b) event := by
  cases step with
  | wrapper i live pc fetched grant =>
    have code : ¬ Span s.pc 4 a := safe.1
    have moved := Step.wrapper (s := patchState s a b) i live pc ((fetch_patch code).trans fetched)
      (grants_patch s a b _ grant safe (widths s i))
    rw [wrapper_patch base s i a b grant safe, observed_patch] at moved
    exact moved
  | flags site step =>
    rename_i e
    refine .flags site (step.patch a b ⟨?_, ?_⟩)
    · intro i hit
      exact safe.1 ⟨i.val, i.isLt, hit.symm⟩
    · intro p n seen i hit
      rcases seen with read | write
      · have member : (p, n, false) ∈ (flagsAccess e).2 :=
          List.mem_map.mpr ⟨.read p n, read, rfl⟩
        exact safe.2 p n false member ⟨i.val, i.isLt, hit.symm⟩
      · have member : (p, n, true) ∈ (flagsAccess e).2 :=
          List.mem_map.mpr ⟨.write p n, write, rfl⟩
        exact safe.2 p n true member ⟨i.val, i.isLt, hit.symm⟩
  | topic site step =>
    rename_i e
    refine .topic site (TopicAt.ARM64.observed_patch step a b ?_ ?_)
    · intro i hit
      exact safe.1 ⟨i.val, i.isLt, hit.symm⟩
    · intro p n seen i hit
      let w := e.1 == topicEntry base + 16
      have member : (p, n, w) ∈ (topicAccess (topicEntry base) e).2 := by
        simp [topicAccess, seen, w]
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
    Interleaves base events slots s (applyStateWrites t slots.flatten) := by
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

end Libp2p.WantsPartial.ARM64
