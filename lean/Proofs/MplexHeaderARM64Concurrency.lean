import Proofs.MplexHeaderARM64

namespace Libp2p.MplexHeader.ARM64

variable [placement : Placement]
open Arm64
set_option maxRecDepth 4096
open VarintPut.ARM64 (Access applyStateWrites)
open VarintLength.ARM64 (patchState read64_patch canRead_patch write64_commute_patch write8_allPerm)

abbrev PeerWrite := BitVec 64 × BitVec 8

def PeerSafe (event : Access) (a : BitVec 64) : Prop :=
  ¬Span event.1 4 a ∧ ∀ p n, event.2 = some (p,n) → ¬Span p n a

private theorem patched_fetch {base : BitVec 64} {s : State} {a : BitVec 64} {b : BitVec 8}
    (away : ¬Span s.pc 4 a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc = (program base).fetchMem s.mem s.pc := by
  have agree : Memory.Agree (patchState s a b).mem s.mem s.pc 4 := by
    intro q member
    have neat : q ≠ a := fun equal => away (equal ▸ member)
    simp [patchState, State.setMem, Arm64.Memory.write8, neat]
  change (program base).fetchMem (patchState s a b).mem s.pc = _
  unfold Program.fetchMem
  rw [agree.canExec, agree.read32]

omit placement in
private theorem pair_separate {p a : BitVec 64} (away : ¬Span p 16 a) :
    (∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) ∧
    (∀ i : Fin 8, p + 8#64 + BitVec.ofNat 64 i.val ≠ a) :=
  ⟨fun i h => away ⟨i.val, by omega, h.symm⟩,
    fun i h => away (subspan (offset := 8) (by decide) ⟨i.val, i.isLt, h.symm⟩)⟩

omit placement in
private theorem pair_store_patch (m : Arm64.Memory) (p a left right : BitVec 64) (b : BitVec 8)
    (away : ¬Span p 16 a) :
    (((m.write8 a b).write64 p left).write64 (p + 8#64) right) =
      (((m.write64 p left).write64 (p + 8#64) right).write8 a b) := by
  obtain ⟨f, g⟩ := pair_separate away
  rw [write64_commute_patch _ _ _ _ _ (fun i => (f i).symm),
    write64_commute_patch _ _ _ _ _ (fun i => (g i).symm)]

omit placement in
private theorem pair_load_patch (m : Arm64.Memory) (p a : BitVec 64) (b : BitVec 8)
    (away : ¬Span p 16 a) :
    ((m.write8 a b).read64 p = m.read64 p ∧ (m.write8 a b).read64 (p + 8#64) = m.read64 (p + 8#64)) ∧
    ((m.write8 a b).canRead p 8 = m.canRead p 8 ∧
      (m.write8 a b).canRead (p + 8#64) 8 = m.canRead (p + 8#64) 8) := by
  obtain ⟨f, g⟩ := pair_separate away
  exact ⟨⟨read64_patch _ _ _ _ f, read64_patch _ _ _ _ g⟩,
    ⟨canRead_patch _ _ _ _ f, canRead_patch _ _ _ _ g⟩⟩

omit placement in
private theorem canWrite_patch (s : State) (a p : BitVec 64) (b : BitVec 8) :
    (patchState s a b).mem.canWrite p 8 = s.mem.canWrite p 8 :=
  write8_allPerm _ _ _ _ _ _

omit placement in
private theorem observe_patch (s : State) (a : BitVec 64) (b : BitVec 8) (i : Instr) :
    observe (patchState s a b) i = observe s i := by
  cases i <;> rfl

omit placement in
private theorem stack_set_patch (s : State) (m : Arm64.Memory) (sp a : BitVec 64) (b : BitVec 8) :
    ((s.setMem (m.write8 a b)).writeReg64 .sp sp).advancePC =
      patchState ((s.setMem m).writeReg64 .sp sp).advancePC a b := by
  simp [patchState, State.setMem, State.writeReg64, State.advancePC]

private theorem store_return_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (grant : allowed s instructions[0]!) (apart : ¬Span (enterStack s) 16 a) :
    allowed (patchState s a b) instructions[0]! ∧
    (program base).evalInst instructions[0]! (patchState s a b) =
      patchState ((program base).evalInst instructions[0]! s) a b := by
  change s.spAligned = true ∧ s.mem.canWrite (enterStack s) 8 = true ∧
    s.mem.canWrite (enterStack s + 8#64) 8 = true at grant
  have g0 := (canWrite_patch s a (enterStack s) b).trans grant.2.1
  have g1 := (canWrite_patch s a (enterStack s + 8#64) b).trans grant.2.2
  refine ⟨⟨grant.1, g0, g1⟩, ?_⟩
  rw [spill_return base (patchState s a b) grant.1 g0 g1, spill_return base s grant.1 grant.2.1 grant.2.2]
  let m := s.mem
  let p := enterStack s
  change (((s.setMem (((m.write8 a b).write64 p (s.readReg64 .x29)).write64 (p + 8#64)
    (s.readReg64 .lr))).writeReg64 .sp p).advancePC) = _
  rw [pair_store_patch m p a _ _ b apart]
  exact stack_set_patch s _ p a b

private theorem store_arguments_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (grant : allowed s instructions[2]!) (apart : ¬Span (s.sp + 16#64) 16 a) :
    allowed (patchState s a b) instructions[2]! ∧
    (program base).evalInst instructions[2]! (patchState s a b) =
      patchState ((program base).evalInst instructions[2]! s) a b := by
  change s.spAligned = true ∧ s.mem.canWrite (s.sp + 16#64) 8 = true ∧
    s.mem.canWrite (s.sp + 16#64 + 8#64) 8 = true at grant
  have g0 := (canWrite_patch s a (s.sp + 16#64) b).trans grant.2.1
  have g1 := (canWrite_patch s a (s.sp + 16#64 + 8#64) b).trans grant.2.2
  refine ⟨⟨grant.1, g0, g1⟩, ?_⟩
  rw [spill_arguments base (patchState s a b) grant.1 g0 g1, spill_arguments base s grant.1 grant.2.1 grant.2.2]
  let m := s.mem
  let p := s.sp + 16#64
  change ((s.setMem (((m.write8 a b).write64 p (s.readReg64 .x0)).write64 (p + 8#64)
    (s.readReg64 .x1))).advancePC) = _
  rw [pair_store_patch m p a _ _ b apart]
  rfl

private theorem load_arguments_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (grant : allowed s instructions[4]!) (apart : ¬Span (s.sp + 16#64) 16 a) :
    allowed (patchState s a b) instructions[4]! ∧
    (program base).evalInst instructions[4]! (patchState s a b) =
      patchState ((program base).evalInst instructions[4]! s) a b := by
  change s.spAligned = true ∧ s.mem.canRead (s.sp + 16#64) 8 = true ∧
    s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true at grant
  obtain ⟨⟨same0, same1⟩, ⟨read0, read1⟩⟩ := pair_load_patch s.mem (s.sp + 16#64) a b apart
  have g0 := read0.trans grant.2.1
  have g1 := read1.trans grant.2.2
  refine ⟨⟨grant.1, g0, g1⟩, ?_⟩
  rw [restore_arguments base (patchState s a b) grant.1 g0 g1, restore_arguments base s grant.1 grant.2.1 grant.2.2]
  let p := s.sp + 16#64
  change ((((patchState s a b).writeReg64 .x0 ((s.mem.write8 a b).read64 p)).writeReg64
    .x1 ((s.mem.write8 a b).read64 (p + 8#64))).advancePC) = _
  rw [same0, same1]
  rfl

omit placement in
private theorem restore_regs_patch (s : State) (sp fp lr a : BitVec 64) (b : BitVec 8) :
    ((((patchState s a b).writeReg64 .sp sp).writeReg64 .x29 fp).writeReg64 .lr lr).advancePC =
      patchState (((s.writeReg64 .sp sp).writeReg64 .x29 fp).writeReg64 .lr lr).advancePC a b := by
  simp [patchState, State.setMem, State.writeReg64, State.advancePC]

private theorem load_return_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (grant : allowed s instructions[8]!) (apart : ¬Span s.sp 16 a) :
    allowed (patchState s a b) instructions[8]! ∧
    (program base).evalInst instructions[8]! (patchState s a b) =
      patchState ((program base).evalInst instructions[8]! s) a b := by
  change s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8#64) 8 = true at grant
  obtain ⟨⟨same0, same1⟩, ⟨read0, read1⟩⟩ := pair_load_patch s.mem s.sp a b apart
  have g0 := read0.trans grant.2.1
  have g1 := read1.trans grant.2.2
  refine ⟨⟨grant.1, g0, g1⟩, ?_⟩
  rw [restore_return base (patchState s a b) grant.1 g0 g1, restore_return base s grant.1 grant.2.1 grant.2.2]
  change (((((patchState s a b).writeReg64 .sp (s.sp + 32#64)).writeReg64 .x29
    ((s.mem.write8 a b).read64 s.sp)).writeReg64 .lr ((s.mem.write8 a b).read64 (s.sp + 8#64))).advancePC) = _
  rw [same0, same1]
  exact restore_regs_patch s _ _ _ a b

private theorem instruction_peer (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (i : Fin 10) (grant : allowed s instructions[i.val]!) (safe : PeerSafe (observe s instructions[i.val]!) a) :
    allowed (patchState s a b) instructions[i.val]! ∧
    (program base).evalInst instructions[i.val]! (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val]! s) a b := by
  have choices : ∀ j : Fin 10, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 := by decide +kernel
  rcases choices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact store_return_peer base s a b grant (safe.2 _ _ rfl)
  · refine ⟨trivial, ?_⟩
    change (program base).evalInst instructions[1]! (patchState s a b) =
      patchState ((program base).evalInst instructions[1]! s) a b
    rw [set_frame_pointer, set_frame_pointer]
    rfl
  · exact store_arguments_peer base s a b grant (safe.2 _ _ rfl)
  · exact ⟨trivial, rfl⟩
  · exact load_arguments_peer base s a b grant (safe.2 _ _ rfl)
  · refine ⟨trivial, ?_⟩
    change (program base).evalInst instructions[5]! (patchState s a b) =
      patchState ((program base).evalInst instructions[5]! s) a b
    rw [(offset_arguments base _).1, (offset_arguments base _).1]
    rfl
  · refine ⟨trivial, ?_⟩
    change (program base).evalInst instructions[6]! (patchState s a b) =
      patchState ((program base).evalInst instructions[6]! s) a b
    rw [(offset_arguments base _).2, (offset_arguments base _).2]
    rfl
  · exact ⟨trivial, rfl⟩
  · exact load_return_peer base s a b grant (safe.2 _ _ rfl)
  · exact ⟨trivial, rfl⟩

omit placement in
theorem observed_pc (s : State) (i : Instr) : (observe s i).1 = s.pc := by
  cases i <;> first | rfl | (rename_i width _ _ _ _; cases width <;> rfl)

theorem GrantedStep.patch {base : BitVec 64} {s t : State} {i : Fin 10}
    (run : GrantedStep base i s t) (a : BitVec 64) (b : BitVec 8)
    (safe : PeerSafe (observe s instructions[i.val]!) a) :
    GrantedStep base i (patchState s a b) (patchState t a b) := by
  obtain ⟨⟨pc, running, fetched, rfl⟩, grants⟩ := run
  obtain ⟨grants', commute⟩ := instruction_peer base s a b i grants safe
  have away : ¬Span s.pc 4 a := by simpa only [observed_pc] using safe.1
  exact ⟨⟨pc, running, (patched_fetch away).trans fetched, commute.symm⟩, grants'⟩

inductive Step (base : BitVec 64) : State → Access → State → Prop where
  | wrapper {s t : State} {i : Fin 10} : GrantedStep base i s t →
      Step base s (observe s instructions[i.val]!) t
  | writer {s t : State} {e : Access} :
      VarintPut.ARM64.ObservedStep (VarintPut.ARM64.program (MplexHeader.ARM64.writer base)) s t e →
      Step base s e t

theorem Step.patch {base : BitVec 64} {s t : State} {e : Access}
    (step : Step base s e t) (a : BitVec 64) (b : BitVec 8) (safe : PeerSafe e a) :
    Step base (patchState s a b) e (patchState t a b) := by
  cases step with
  | wrapper run =>
    have edge := Step.wrapper ((run.patch a b safe))
    rwa [observe_patch] at edge
  | writer edge =>
    exact .writer (VarintPut.ARM64.observed_patch edge a b
      (fun j hit => safe.1 ⟨j.val, j.isLt, hit.symm⟩)
      (fun p n addr j within hit => safe.2 p n addr ⟨j, within, hit.symm⟩))

inductive Retires (base : BitVec 64) : State → List Access → State → Prop where
  | done (s : State) : Retires base s [] s
  | cpu {s t u : State} {e : Access} {trace : List Access} :
      Step base s e t → Retires base t trace u → Retires base s (e :: trace) u

theorem Retires.append {base : BitVec 64} {s t u : State} {left right : List Access}
    (a : Retires base s left t) (b : Retires base t right u) :
    Retires base s (left ++ right) u := by
  induction a with
  | done => exact b
  | cpu edge _ ih => exact .cpu edge (ih b)

theorem Retires.writer {base : BitVec 64} {s t : State} {trace : List Access}
    (run : VarintPut.ARM64.Retires (VarintPut.ARM64.program (MplexHeader.ARM64.writer base)) trace s t) :
    Retires base s trace t := by
  induction run with
  | done => exact .done _
  | next edge _ ih => exact .cpu (.writer edge) ih

theorem Invocation.retires {base : BitVec 64} {s t : State} {trace : List Access}
    (run : Invocation base s trace t) : Retires base s trace t := by
  induction run with
  | done => exact .done _
  | localStep edge _ ih => exact .cpu (.wrapper edge) ih
  | writerStep run _ ih => exact (Retires.writer run).append ih

theorem Retires.patch {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base s events t) (a : BitVec 64) (b : BitVec 8)
    (safe : ∀ e ∈ events, PeerSafe e a) :
    Retires base (patchState s a b) events (patchState t a b) := by
  induction run with
  | done => exact .done _
  | cpu edge _ ih =>
    exact .cpu (edge.patch a b (safe _ List.mem_cons_self))
      (ih (fun e mem => safe e (List.mem_cons_of_mem _ mem)))

theorem Retires.patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base s events t) (writes : List PeerWrite)
    (safe : ∀ w ∈ writes, ∀ e ∈ events, PeerSafe e w.1) :
    Retires base (applyStateWrites s writes) events (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    exact ih (run.patch w.1 w.2 (safe w List.mem_cons_self))
      (fun k mem => safe k (List.mem_cons_of_mem _ mem))

inductive Interleaves (base : BitVec 64) : State → List Access → List (List PeerWrite) → State → Prop where
  | done (s : State) : Interleaves base s [] [] s
  | cpu {s after final : State} {e : Access} {trace : List Access}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) e after → Interleaves base after trace slots final →
      Interleaves base s (e :: trace) (batch :: slots) final

theorem Retires.schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base s events t) (slots : List (List PeerWrite))
    (length : slots.length = events.length)
    (allowed : ∀ w ∈ slots.flatten, ∀ e ∈ events, PeerSafe e w.1) :
    Interleaves base s events slots (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => exact .done _
    | cons _ _ => simp at length
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons first rest =>
      have batch : ∀ w ∈ first, ∀ e' ∈ e :: tail, PeerSafe e' w.1 :=
        fun w hw e' hs => allowed w (by simp [hw]) e' hs
      have patches := run.patches first batch
      cases patches with
      | cpu step remaining =>
        rw [List.flatten_cons, VarintPut.ARM64.applyStateWrites_append]
        exact .cpu step (ih remaining rest (by simpa using length) (fun w hw e' hs =>
          allowed w (by simp [hw]) e' (List.mem_cons_of_mem _ hs)))

def wrapperStart (base stack : BitVec 64) : List Access :=
  [(atSite base 0, some (stack, 16)), (atSite base 1, none),
   (atSite base 2, some (stack + 16#64, 16)), (atSite base 3, none)]

def wrapperBody (base stack : BitVec 64) : List Access :=
  [(atSite base 4, some (stack + 16#64, 16)), (atSite base 5, none),
   (atSite base 6, none), (atSite base 7, none)]

def wrapperEnd (base stack : BitVec 64) : List Access :=
  [(atSite base 8, some (stack, 16)), (atSite base 9, none)]

omit placement in
private theorem sp_after_pair (s : State) (m : Arm64.Memory) (x : BitVec 64) :
    ((s.setMem m).writeReg64 .sp x).advancePC.sp = x := rfl

omit placement in
private theorem sp_after_fp (s : State) : (s.writeReg64 .x29 s.sp).advancePC.sp = s.sp := rfl

private theorem retire_start (base : BitVec 64) (s : State) (edges : PrologueFetched base s) :
    Retires base s (wrapperStart base (enterStack s)) (firstCall base s) := by
  obtain ⟨a, b, t0, t1, t2, t3⟩ := edges
  have w0 : s.spAligned = true ∧ s.mem.canWrite (enterStack s) 8 = true ∧
    s.mem.canWrite (enterStack s + 8#64) 8 = true := t0.2
  have atA : a.sp = enterStack s := by
    rw [t0.1.2.2.2]
    change ((program base).evalInst instructions[0]! s).sp = _
    rw [spill_return base s w0.1 w0.2.1 w0.2.2]
    exact sp_after_pair s _ (enterStack s)
  have atB : b.sp = enterStack s := by
    rw [t1.1.2.2.2]
    change ((program base).evalInst instructions[1]! a).sp = _
    rw [set_frame_pointer]
    exact (sp_after_fp a).trans atA
  have h0 : observe s instructions[0]! = (atSite base 0, some (enterStack s, 16)) := by
    change (s.pc, some (enterStack s, 16)) = _
    rw [t0.1.1]
  have h1 : observe a instructions[1]! = (atSite base 1, none) := by
    change (a.pc, none) = _
    rw [t1.1.1]
  have h2 : observe b instructions[2]! = (atSite base 2, some (enterStack s + 16#64, 16)) := by
    change (b.pc, some (b.sp + 16#64, 16)) = _
    rw [t2.1.1, atB]
  have h3 : observe (prologue base s) instructions[3]! = (atSite base 3, none) := by
    change ((prologue base s).pc, none) = _
    rw [t3.1.1]
  unfold wrapperStart
  rw [← h0, ← h1, ← h2, ← h3]
  exact .cpu (.wrapper t0) (.cpu (.wrapper t1) (.cpu (.wrapper t2) (.cpu (.wrapper t3) (.done _))))

private theorem retire_middle (base stack : BitVec 64) (s : State) (edges : MiddleFetched base s)
    (atSP : s.sp = stack) : Retires base s (wrapperBody base stack) (secondCall base s) := by
  obtain ⟨a, b, c, t4, t5, t6, t7⟩ := edges
  have h4 : observe s instructions[4]! = (atSite base 4, some (stack + 16#64, 16)) := by
    change (s.pc, some (s.sp + 16#64, 16)) = _
    rw [t4.1.1, atSP]
  have h5 : observe a instructions[5]! = (atSite base 5, none) := by
    change (a.pc, none) = _
    rw [t5.1.1]
  have h6 : observe b instructions[6]! = (atSite base 6, none) := by
    change (b.pc, none) = _
    rw [t6.1.1]
  have h7 : observe c instructions[7]! = (atSite base 7, none) := by
    change (c.pc, none) = _
    rw [t7.1.1]
  unfold wrapperBody
  rw [← h4, ← h5, ← h6, ← h7]
  exact .cpu (.wrapper t4) (.cpu (.wrapper t5) (.cpu (.wrapper t6) (.cpu (.wrapper t7) (.done _))))

private theorem retire_end (base stack : BitVec 64) (s : State) (edges : EpilogueFetched base s)
    (atSP : s.sp = stack) : Retires base s (wrapperEnd base stack) (epilogue base s) := by
  obtain ⟨a, t8, t9⟩ := edges
  have h8 : observe s instructions[8]! = (atSite base 8, some (stack, 16)) := by
    change (s.pc, some (s.sp, 16)) = _
    rw [t8.1.1, atSP]
  have h9 : observe a instructions[9]! = (atSite base 9, none) := by
    change (a.pc, none) = _
    rw [t9.1.1]
  unfold wrapperEnd
  rw [← h8, ← h9]
  exact .cpu (.wrapper t8) (.cpu (.wrapper t9) (.done _))

def publicTrace (base : BitVec 64) (s : State) : List Access :=
  wrapperStart base (enterStack s) ++
  VarintPut.ARM64.publicEvents (writer base) (s.readReg64 .x0) (s.readReg64 .x1)
    (s.mem.read64 (s.readReg64 .x0)) ++
  wrapperBody base (enterStack s) ++
  VarintPut.ARM64.publicEvents (writer base) (s.readReg64 .x0 + 8#64) (s.readReg64 .x1 + 24#64)
    (s.mem.read64 (s.readReg64 .x0 + 8#64)) ++
  wrapperEnd base (enterStack s)

def MayWrite (s : State) (a : BitVec 64) : Prop :=
  Span (s.readReg64 .x1) 48 a ∨ Span (enterStack s) 32 a

def MayAccess (s : State) (a : BitVec 64) : Prop :=
  Span (s.readReg64 .x0) 16 a ∨ MayWrite s a

def Code (base : BitVec 64) (a : BitVec 64) : Prop :=
  Span base 40 a ∨ Span (writer base) 60 a

def Within (base : BitVec 64) (s : State) (e : Access) : Prop :=
  (∀ i : Fin 4, Code base (e.1 + BitVec.ofNat 64 i.val)) ∧
  ∀ a n, e.2 = some (a, n) → ∀ j < n, MayAccess s (a + BitVec.ofNat 64 j)

private theorem wrapper_within (base : BitVec 64) (s : State) (e : Access)
    (seen : e ∈ wrapperStart base (enterStack s) ++ wrapperBody base (enterStack s) ++ wrapperEnd base (enterStack s)) :
    Within base s e := by
  have events (i : Fin 10) (data : Option (BitVec 64 × Nat))
      (good : ∀ p n, data = some (p,n) → ∀ j < n, Span (enterStack s) 32 (p + BitVec.ofNat 64 j)) :
      Within base s (atSite base i, data) := by
    constructor
    · intro j
      exact .inl (subspan (offset := 4 * i.val) (by have := i.isLt; omega) ⟨j.val, j.isLt, rfl⟩)
    · intro p n h j hj
      exact .inr (.inr (good p n h j hj))
  have noAccess : ∀ i : Fin 10, Within base s (atSite base i, none) :=
    fun i => events i none (fun _ _ h => by contradiction)
  have firstWord : ∀ i : Fin 10, Within base s (atSite base i, some (enterStack s, 16)) := by
    intro i
    apply events
    intro p n h j hj
    have eq := Option.some.inj h
    have address := (Prod.mk.inj eq).1
    rw [← address]
    have bound := (Prod.mk.inj eq).2
    exact ⟨j, by omega, rfl⟩
  have secondWord : ∀ i : Fin 10, Within base s (atSite base i, some (enterStack s + 16#64, 16)) := by
    intro i
    apply events
    intro p n h j hj
    have eq := Option.some.inj h
    have address := (Prod.mk.inj eq).1
    rw [← address]
    have bound := (Prod.mk.inj eq).2
    exact subspan (offset := 16) (size := 16) (by decide) ⟨j, by omega, rfl⟩
  simp only [wrapperStart, wrapperBody, wrapperEnd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl)
  · exact firstWord 0
  · exact noAccess 1
  · exact secondWord 2
  · exact noAccess 3
  · exact secondWord 4
  · exact noAccess 5
  · exact noAccess 6
  · exact noAccess 7
  · exact firstWord 8
  · exact noAccess 9

private theorem writer_within {base : BitVec 64} {s c : State} {offsetIn offsetOut : Nat}
    (entry : VarintPut.ARM64.Entry (writer base) c)
    (inAt : c.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 offsetIn)
    (outAt : c.readReg64 .x1 = s.readReg64 .x1 + BitVec.ofNat 64 offsetOut)
    (inFit : offsetIn + 8 ≤ 16) (outFit : offsetOut + 24 ≤ 48)
    (e : Access) (inTrace : e ∈ VarintPut.ARM64.trace (writer base) c) : Within base s e := by
  obtain ⟨_, _, footprint, _, _⟩ := VarintPut.ARM64.equal.memorySafety _ _ entry
  obtain ⟨⟨i, hi, atPC⟩, access⟩ := footprint e inTrace
  constructor
  · intro j
    rw [atPC]
    exact .inr (subspan (offset := i) hi ⟨j.val, j.isLt, rfl⟩)
  · intro p n hit j hj
    rcases access p n hit j hj with input | output
    · rw [inAt] at input
      exact .inl (subspan inFit input)
    · rw [outAt] at output
      exact .inr (.inl (subspan outFit output))

def RecordMatches (m : Arm64.Memory) (address : BitVec 64) (value : UInt64) : Prop :=
  let bytes := (VarintPut.reference value).map UInt8.toBitVec
  (∀ i, i < 8 → m.read8 (address + BitVec.ofNat 64 i) =
    ((BitVec.ofNat 64 bytes.length) >>> (8 * i)).setWidth 8) ∧
  (∀ i, i < 16 → m.read8 (address + 8#64 + BitVec.ofNat 64 i) = bytes[i]?.getD 0)

omit placement in
private theorem record_of_writer (s : State) (m : Arm64.Memory) (result : BitVec 64) (value : UInt64)
    (pointer : s.readReg64 .x1 = result) (read : VarintPut.ARM64.value s = value)
    (output : VarintPut.ARM64.Output s m) : RecordMatches m result value := by
  unfold RecordMatches
  unfold VarintPut.ARM64.Output VarintPut.ARM64.payloadByte VarintPut.ARM64.bytes at output
  rw [pointer, read] at output
  exact output

structure Result (s final : State) : Prop where
  status : final.readReg64 .x0 = 0
  ret : final.pc = s.readReg64 .lr
  framePointer : final.readReg64 .x29 = s.readReg64 .x29
  link : final.readReg64 .lr = s.readReg64 .lr
  stack : final.sp = s.sp
  preserved : ∀ r, ProtectedReg r → final.readReg64 r = s.readReg64 r
  ambient : noStackAmbient final = noStackAmbient s
  first : RecordMatches final.mem (s.readReg64 .x1) (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
  second : RecordMatches final.mem (s.readReg64 .x1 + 24#64)
    (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0 + 8#64)))
  frame : ∀ a, ¬MayWrite s a → final.mem.cells a = s.mem.cells a

theorem public_execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ final, Retires base s (publicTrace base s) final ∧ Result s final ∧ (publicTrace base s).length ≤ 140 ∧
      ∀ e ∈ publicTrace base s, Within base s e := by
  obtain ⟨f1, f2, final, run1, run2, start, body, finish, rfl, pc, sp, fp, lr, status, first, second, frame,
    v1, v2, ambient, preserved, _, _, sp1, sp2, in1, out1, in2, out2, e2, bound⟩ := serial_execution base s entry
  let e1 := first_call_entry base s entry
  have trace1 : VarintPut.ARM64.trace (writer base) (firstCall base s) =
      VarintPut.ARM64.publicEvents (writer base) (s.readReg64 .x0) (s.readReg64 .x1)
        (s.mem.read64 (s.readReg64 .x0)) := by
    unfold VarintPut.ARM64.trace
    rw [in1, out1, v1]
  have trace2 : VarintPut.ARM64.trace (writer base) (secondCall base f1) =
      VarintPut.ARM64.publicEvents (writer base) (s.readReg64 .x0 + 8#64) (s.readReg64 .x1 + 24#64)
        (s.mem.read64 (s.readReg64 .x0 + 8#64)) := by
    unfold VarintPut.ARM64.trace
    rw [in2, out2, v2]
  have all := ((((retire_start base s start).append (Retires.writer run1)).append
    (retire_middle base (enterStack s) f1 body sp1)).append (Retires.writer run2)).append
      (retire_end base (enterStack s) f2 finish sp2)
  refine ⟨_, ?_, ⟨status, pc, fp, lr, sp, preserved, ambient, record_of_writer _ _ _ _ out1 v1 first,
    record_of_writer _ _ _ _ out2 v2 second,
    fun a away => frame a (fun inside => away (.inr inside)) (fun inside => away (.inl inside))⟩, ?_, ?_⟩
  · unfold publicTrace
    rw [← trace1, ← trace2]
    exact all
  · unfold publicTrace
    rw [← trace1, ← trace2]
    simp only [List.length_append]
    change 4 + _ + 4 + _ + 2 ≤ 140
    omega
  · intro event seen
    unfold publicTrace at seen
    rw [← trace1, ← trace2] at seen
    simp only [List.mem_append] at seen
    rcases seen with ((((h | h) | h) | h) | h)
    · exact wrapper_within base s event (by simp [h])
    · exact writer_within e1 (offsetIn := 0) (offsetOut := 0)
        (by simpa only [BitVec.add_zero] using in1) (by simpa only [BitVec.add_zero] using out1)
        (by decide) (by decide) event h
    · exact wrapper_within base s event (by simp [h])
    · exact writer_within e2 (offsetIn := 8) (offsetOut := 24) in2 out2 (by decide) (by decide) event h
    · exact wrapper_within base s event (by simp [h])

omit placement in
private theorem writes_state (s : State) (writes : List PeerWrite) :
    applyStateWrites s writes = s.setMem (applyStateWrites s writes).mem := by
  induction writes generalizing s with
  | nil => cases s; rfl
  | cons w tail ih => exact ih (patchState s w.1 w.2)

omit placement in
private theorem writes_cells (s : State) (writes : List PeerWrite) (a : BitVec 64)
    (apart : ∀ w ∈ writes, a ≠ w.1) :
    (applyStateWrites s writes).mem.cells a = s.mem.cells a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w tail ih =>
    change (applyStateWrites (patchState s w.1 w.2) tail).mem.cells a = _
    rw [ih _ (fun k hk => apart k (List.mem_cons_of_mem _ hk))]
    simp [patchState, State.setMem, Arm64.Memory.write8, apart w List.mem_cons_self]

omit placement in
private theorem writes_congr (s t : State) (writes : List PeerWrite) (a : BitVec 64)
    (same : s.mem.cells a = t.mem.cells a) :
    (applyStateWrites s writes).mem.cells a = (applyStateWrites t writes).mem.cells a := by
  induction writes generalizing s t with
  | nil => exact same
  | cons w tail ih =>
    apply ih
    change (s.mem.write8 w.1 w.2).cells a = (t.mem.write8 w.1 w.2).cells a
    by_cases hit : a = w.1
    · subst a
      simp [Arm64.Memory.write8, Arm64.Memory.rawPerm, same]
    · simpa [Arm64.Memory.write8, hit] using same

omit placement in
private theorem record_preserved {m n : Arm64.Memory} {addr : BitVec 64} {value : UInt64}
    (output : RecordMatches m addr value) (same : Memory.Agree n m addr 24) :
    RecordMatches n addr value := by
  constructor
  · intro i hi
    exact (same.atByte ⟨i, by omega⟩).trans (output.1 i hi)
  · intro i hi
    have same' := same.atByte ⟨8 + i, by omega⟩
    simp only [BitVec.ofNat_add, BitVec.add_assoc] at same' ⊢
    exact same'.trans (by simpa only [BitVec.add_assoc] using output.2 i hi)

def PeerLoan (base : BitVec 64) (s : State) (a : BitVec 64) : Prop :=
  ¬Code base a ∧ ¬MayAccess s a

theorem scheduled_execution (base : BitVec 64) (s : State) (entry : Entry base s)
    (slots : List (List PeerWrite)) (length : slots.length = (publicTrace base s).length)
    (loans : ∀ w ∈ slots.flatten, PeerLoan base s w.1) :
    ∃ final, Interleaves base s (publicTrace base s) slots final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.readReg64 .x29 = s.readReg64 .x29 ∧ final.readReg64 .lr = s.readReg64 .lr ∧
      (∀ r, ProtectedReg r → final.readReg64 r = s.readReg64 r) ∧ noStackAmbient final = noStackAmbient s ∧
      RecordMatches final.mem (s.readReg64 .x1) (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))) ∧
      RecordMatches final.mem (s.readReg64 .x1 + 24#64)
        (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0 + 8#64))) ∧
      ∀ a, ¬MayWrite s a → final.mem.cells a = (applyStateWrites s slots.flatten).mem.cells a := by
  obtain ⟨serial, run, result, _, footprint⟩ := public_execution base s entry
  have safe : ∀ w ∈ slots.flatten, ∀ e ∈ publicTrace base s, PeerSafe e w.1 := by
    intro w h e seen
    have within := footprint e seen
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, address⟩
      exact (loans w h).1 (address ▸ within.1 ⟨i, hi⟩)
    · rintro p n read ⟨i, hi, address⟩
      exact (loans w h).2 (address ▸ within.2 p n read i hi)
  let final := applyStateWrites serial slots.flatten
  have scheduled := run.schedule slots length safe
  have retained (a : BitVec 64) (inside : MayWrite s a) : final.mem.cells a = serial.mem.cells a :=
    writes_cells serial slots.flatten a (fun w hw address => (loans w hw).2 (.inr (address ▸ inside)))
  have first := record_preserved result.first (n := final.mem)
    (fun a ⟨i, hi, aAt⟩ => retained a (.inl ⟨i, by omega, aAt⟩))
  have second := record_preserved result.second (n := final.mem)
    (fun a inside => retained a (.inl (subspan (offset := 24) (by decide) inside)))
  have restored : final = serial.setMem final.mem := writes_state serial slots.flatten
  refine ⟨final, scheduled, ?_, ?_, ?_, ?_, ?_, ?_, ?_, first, second, ?_⟩
  · rw [restored]
    exact result.status
  · rw [restored]
    exact result.ret
  · rw [restored]
    exact result.stack
  · rw [restored]
    exact result.framePointer
  · rw [restored]
    exact result.link
  · intro r keep
    rw [restored]
    cases r <;> exact result.preserved _ keep
  · rw [restored]
    exact result.ambient
  · intro a away
    exact writes_congr serial s slots.flatten a (result.frame a away)

theorem public_trace_equal (base : BitVec 64) (s t : State)
    (inPtr : s.readReg64 .x0 = t.readReg64 .x0) (outPtr : s.readReg64 .x1 = t.readReg64 .x1)
    (stack : s.sp = t.sp)
    (key : s.mem.read64 (s.readReg64 .x0) = t.mem.read64 (t.readReg64 .x0))
    (length : s.mem.read64 (s.readReg64 .x0 + 8#64) = t.mem.read64 (t.readReg64 .x0 + 8#64)) :
    publicTrace base s = publicTrace base t := by
  unfold publicTrace enterStack
  rw [key, length, inPtr, outPtr, stack]

end Libp2p.MplexHeader.ARM64
