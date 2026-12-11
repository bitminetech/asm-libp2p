import Proofs.PeerARM64Return
import Proofs.SlotARM64Concurrency

namespace Libp2p.Peer.ARM64

open Arm64
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch canRead_patch write64_commute_patch write8_allPerm)
open Slot.ARM64 (x2 x3 x4 x5)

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
private theorem data_agree (s : State) (p a : Val) (n : Nat) (b : BitVec 8)
    (avoid : ¬ Span p n a) : Agree (patchState s a b).mem s.mem p n := by
  intro q member
  have other : q ≠ a := fun eq => avoid (eq ▸ member)
  simp [patchState, State.setMem, Memory.write8, other]

omit placement in
private theorem grants_patch (s : State) (a : Val) (b : BitVec 8) (inst : Instr)
    (grant : granted s inst) (safe : PeerSafe (observed s inst) a) :
    granted (patchState s a b) inst := by
  constructor
  · intro p n w member
    rw [observed_patch] at member
    have allowed := grant.1 p n w member
    cases w
    · exact (data_agree s p a n b (safe.2 p n false member)).canRead.trans allowed
    · exact (write8_allPerm _ _ _ _ _ _).trans allowed
  · cases inst <;> try exact grant.2
    all_goals split <;> exact grant.2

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

private theorem instruction_patch (base : Val) (s : State) (i : Fin 24)
    (a : Val) (b : BitVec 8) (grant : granted s instructions[i.val]!)
    (safe : PeerSafe (observed s instructions[i.val]!) a) :
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have sites : ∀ j : Fin 24, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
      j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨
      j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
      j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨
      j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 := by
    decide +kernel
  rcases sites i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have left : (frame s, 8, true) ∈ (observed s instructions[0]!).2 := List.mem_cons_self
    have right : (frame s + 8#64, 8, true) ∈ (observed s instructions[0]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst instructions[0]! (patchState s a b) =
      patchState ((program base).evalInst instructions[0]! s) a b
    have w0 := grant.1 _ _ _ left
    have w1 := grant.1 _ _ _ right
    rw [initial_spill base (patchState s a b) aligned (word_write s _ a b w0) (word_write s _ a b w1),
      initial_spill base s aligned w0 w1]
    let m := s.mem
    let p := frame s
    change (((s.setMem (((m.write8 a b).write64 p (s.readReg64 .x29)).write64 (p + 8#64)
      (s.readReg64 .lr))).writeReg64 .sp p).advancePC) = _
    rw [pair_store m p a _ _ b (safe.2 _ _ _ left) (safe.2 _ _ _ right)]
    exact stack_set_patch s _ p a b
  · change (program base).evalInst instructions[1]! (patchState s a b) =
      patchState ((program base).evalInst instructions[1]! s) a b
    rw [open_frame, open_frame]
    rfl
  · have left : (s.sp + 40#64, 8, true) ∈ (observed s instructions[2]!).2 := List.mem_cons_self
    have right : (s.sp + 40#64 + 8#64, 8, true) ∈ (observed s instructions[2]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ _ _ left
    have w1 := grant.1 _ _ _ right
    change (program base).evalInst instructions[2]! (patchState s a b) =
      patchState ((program base).evalInst instructions[2]! s) a b
    rw [argument_spill base (patchState s a b) aligned (word_write s _ a b w0) (word_write s _ a b w1),
      argument_spill base s aligned w0 w1]
    have memory := pair_store s.mem (s.sp + 40#64) a (s.readReg64 .x0) (s.readReg64 .x2) b
      (safe.2 _ _ _ left) (safe.2 _ _ _ right)
    exact congrArg (fun m => (s.setMem m).advancePC) memory
  · change (program base).evalInst instructions[3]! (patchState s a b) =
      patchState ((program base).evalInst instructions[3]! s) a b
    rw [swap_input, swap_input]
    rfl
  · have member : (node s + 1328#64, 8, false) ∈ (observed s instructions[4]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    change (program base).evalInst instructions[4]! (patchState s a b) =
      patchState ((program base).evalInst instructions[4]! s) a b
    rw [load_start base (patchState s a b) (word_read s _ a b avoid original), load_start base s original]
    exact load_patch s (node s + 1328#64) a b x4 avoid
  · have member : (node s + 1336#64, 8, false) ∈ (observed s instructions[5]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    change (program base).evalInst instructions[5]! (patchState s a b) =
      patchState ((program base).evalInst instructions[5]! s) a b
    rw [load_count base (patchState s a b) (word_read s _ a b avoid original), load_count base s original]
    exact load_patch s (node s + 1336#64) a b x5 avoid
  · have left : (s.sp + 16#64, 8, true) ∈ (observed s instructions[6]!).2 := List.mem_cons_self
    have right : (s.sp + 16#64 + 8#64, 8, true) ∈ (observed s instructions[6]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have w0 := grant.1 _ _ _ left
    have w1 := grant.1 _ _ _ right
    change (program base).evalInst instructions[6]! (patchState s a b) =
      patchState ((program base).evalInst instructions[6]! s) a b
    rw [descriptor_spill base (patchState s a b) aligned (word_write s _ a b w0) (word_write s _ a b w1),
      descriptor_spill base s aligned w0 w1]
    have memory := pair_store s.mem (s.sp + 16#64) a (s.readReg64 x4) (s.readReg64 x5) b
      (safe.2 _ _ _ left) (safe.2 _ _ _ right)
    exact congrArg (fun m => (s.setMem m).advancePC) memory
  · change (program base).evalInst instructions[7]! (patchState s a b) =
      patchState ((program base).evalInst instructions[7]! s) a b
    rw [stride_constant, stride_constant]
    rfl
  · have member : (s.sp + 32#64, 8, true) ∈ (observed s instructions[8]!).2 := List.mem_cons_self
    have original := grant.1 _ _ _ member
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst instructions[8]! (patchState s a b) =
      patchState ((program base).evalInst instructions[8]! s) a b
    rw [store_stride base (patchState s a b) aligned (word_write s _ a b original),
      store_stride base s aligned original]
    exact store_patch s (s.sp + 32#64) (s.readReg64 x4) a b (safe.2 _ _ _ member)
  · change (program base).evalInst instructions[9]! (patchState s a b) =
      patchState ((program base).evalInst instructions[9]! s) a b
    rw [descriptor_arg, descriptor_arg]
    rfl
  · rfl
  · rfl
  · have member : (s.sp + 56#64, 8, false) ∈ (observed s instructions[12]!).2 := List.mem_cons_self
    have grant0 := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst instructions[12]! (patchState s a b) =
      patchState ((program base).evalInst instructions[12]! s) a b
    rw [loadRaw base (patchState s a b) aligned (word_read s _ a b avoid grant0),
      loadRaw base s aligned grant0]
    exact load_patch s (s.sp + 56#64) a b .x0 avoid
  · change (program base).evalInst instructions[13]! (patchState s a b) =
      patchState ((program base).evalInst instructions[13]! s) a b
    rw [branchAbsent, branchAbsent]
    rfl
  · have member : (s.sp + 40#64, 8, false) ∈ (observed s instructions[14]!).2 := List.mem_cons_self
    have grant0 := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst instructions[14]! (patchState s a b) =
      patchState ((program base).evalInst instructions[14]! s) a b
    rw [loadNode base (patchState s a b) aligned (word_read s _ a b avoid grant0),
      loadNode base s aligned grant0]
    exact load_patch s (s.sp + 40#64) a b (.gpr 9#5) avoid
  · change (program base).evalInst instructions[15]! (patchState s a b) =
      patchState ((program base).evalInst instructions[15]! s) a b
    rw [addOffset, addOffset]
    rfl
  · let p := s.readReg64 (.gpr 9#5) + 4#64
    have member : (p, 4, false) ∈ (observed s instructions[16]!).2 := List.mem_cons_self
    have grant0 := grant.1 _ _ _ member
    have same := data_agree s p a 4 b (safe.2 _ _ _ member)
    change (program base).evalInst instructions[16]! (patchState s a b) =
      patchState ((program base).evalInst instructions[16]! s) a b
    rw [loadConnected base (patchState s a b) (same.canRead.trans grant0), loadConnected base s grant0]
    change Handle.ARM64.write (patchState s a b) (.gpr 9#5)
      (((patchState s a b).mem.read32 p).zeroExtend 64) = _
    rw [same.read32]
    rfl
  · change (program base).evalInst instructions[17]! (patchState s a b) =
      patchState ((program base).evalInst instructions[17]! s) a b
    rw [compareConnected, compareConnected]
    rfl
  · change (program base).evalInst instructions[18]! (patchState s a b) =
      patchState ((program base).evalInst instructions[18]! s) a b
    rw [selectConnected, selectConnected]
    rfl
  · have member : (s.sp + 48#64, 8, false) ∈ (observed s instructions[19]!).2 := List.mem_cons_self
    have grant0 := grant.1 _ _ _ member
    have avoid := safe.2 _ _ _ member
    have aligned : s.spAligned = true := grant.2 rfl
    change (program base).evalInst instructions[19]! (patchState s a b) =
      patchState ((program base).evalInst instructions[19]! s) a b
    rw [loadOutput base (patchState s a b) aligned (word_read s _ a b avoid grant0),
      loadOutput base s aligned grant0]
    exact load_patch s (s.sp + 48#64) a b (.gpr 9#5) avoid
  · let p := s.readReg64 (.gpr 9#5) + 0#64
    have member : (p, 8, true) ∈ (observed s instructions[20]!).2 := List.mem_cons_self
    have grant0 := grant.1 _ _ _ member
    have effect (t : State) (permit : t.mem.canWrite (t.readReg64 (.gpr 9#5) + 0#64) 8 = true) :
        (program base).evalInst instructions[20]! t =
          Handle.ARM64.store t (t.readReg64 (.gpr 9#5) + 0#64) (t.readReg64 .x0) := by
      change (program base).evalInst (.str .X64 .x0 (.Offset (.gpr 9#5) 0)) t = _
      simp only [BitVec.add_zero] at permit ⊢
      simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, permit, Memory.writeSized,
        Handle.ARM64.store]
    change (program base).evalInst instructions[20]! (patchState s a b) =
      patchState ((program base).evalInst instructions[20]! s) a b
    rw [effect (patchState s a b) (word_write s _ a b grant0), effect s grant0]
    exact store_patch s p _ a b (safe.2 _ _ _ member)
  · rfl
  · have left : (s.sp, 8, false) ∈ (observed s instructions[22]!).2 := List.mem_cons_self
    have right : (s.sp + 8#64, 8, false) ∈ (observed s instructions[22]!).2 :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have aligned : s.spAligned = true := grant.2 rfl
    have avoidLeft := safe.2 _ _ _ left
    have avoidRight := safe.2 _ _ _ right
    have r0 := grant.1 _ _ _ left
    have r1 := grant.1 _ _ _ right
    change (program base).evalInst instructions[22]! (patchState s a b) =
      patchState ((program base).evalInst instructions[22]! s) a b
    rw [restore_return base (patchState s a b) aligned (word_read s _ a b avoidLeft r0) (word_read s _ a b avoidRight r1),
      restore_return base s aligned r0 r1]
    have p0 := read64_patch s.mem s.sp a b (fun i eq => avoidLeft ⟨i.val, i.isLt, eq.symm⟩)
    have p1 := read64_patch s.mem (s.sp + 8#64) a b (fun i eq => avoidRight ⟨i.val, i.isLt, eq.symm⟩)
    change ((((s.setMem (s.mem.write8 a b)).writeReg64 .sp (s.sp + 80#64)).writeReg64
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
        (grants_patch s a b _ grant safe)
      rw [instruction_patch base s i a b grant safe, observed_patch] at moved
      exact .caller moved
  | callee site step =>
    refine .callee site (Slot.ARM64.observed_patch step a b ?_ ?_)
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

end Libp2p.Peer.ARM64
