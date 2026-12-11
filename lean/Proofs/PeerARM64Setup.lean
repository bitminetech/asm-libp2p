import Proofs.PeerARM64Prefix
import Proofs.ConnHandleARM64Steps

namespace Libp2p.Peer.ARM64

set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

open Arm64
open Slot.ARM64 (x2 x3 x4 x5)
open Handle.ARM64 (load store write)
open MplexHeader (Span Disjoint)
open MplexHeader.ARM64 (sp_alignment)

variable [placement : Placement]

/-- Explicit architectural states at the wrapper's sequential sites. -/
def setup (base : Val) (s : State) (i : Nat) : State :=
  if i = 0 then s else
    let regs := s.regs
    let regs := if 2 ≤ i then regs.write 29#5 (frame s) else regs
    let regs := if 4 ≤ i then regs.write 2#5 (input s) else regs
    let regs := if 5 ≤ i then regs.write 4#5 (if 8 ≤ i then 184#64 else saved s 2) else regs
    let regs := if 6 ≤ i then regs.write 5#5 (saved s 3) else regs
    let regs := if 10 ≤ i then regs.write 1#5 (slot s 2) else regs
    let regs := if 11 ≤ i then regs.write 3#5 (slot s 7) else regs
    let regs := if 12 ≤ i then regs.write 30#5 (site base 12) else regs
    { s with
      sp := frame s
      regs := regs
      mem := spent s (if 9 ≤ i then 7 else if 7 ≤ i then 6 else if 3 ≤ i then 4 else 2)
      pc := if 12 ≤ i then leaf base else site base i }

def ready (base : Val) (s : State) : State := setup base s 12

theorem retireAt {base : Val} {s t : State} {event : Access} (i : Fin 24)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i) (permit : granted s instructions[i.val]!)
    (step : (program base).evalInst instructions[i.val]! s = t)
    (obs : observed s instructions[i.val]! = event) : Step base s t event := by
  subst t event
  exact .caller (.exec i running pc (pc ▸ fetch loaded i) permit)

private theorem start_read {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : s.mem.canRead (node s + 1328#64) 8 = true :=
  e.stateRead 1328 (by have := e.valid.startAfterHeader; have := e.valid.inState; omega)

private theorem count_read {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : s.mem.canRead (node s + 1336#64) 8 = true :=
  e.stateRead 1336 (by have := e.valid.startAfterHeader; have := e.valid.inState; omega)

private theorem table_read_preserved {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (k offset : Nat) (inside : offset + 8 ≤ extent) :
    (spent s k).read64 (node s + BitVec.ofNat 64 offset) =
      s.mem.read64 (node s + BitVec.ofNat 64 offset) :=
  ((spent_agree s k e.stateFrame).subspan (offset := offset) (size := 8) inside).read64

private theorem after_read {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (k : Nat) :
    (spent s k).read64 (node s + 1328#64) = saved s 2 ∧
    (spent s k).read64 (node s + 1336#64) = saved s 3 := by
  have h := e.valid.startAfterHeader
  have j := e.valid.inState
  exact ⟨table_read_preserved e k 1328 (by omega), table_read_preserved e k 1336 (by omega)⟩

omit placement in
theorem frame_nat (s : State) (fits : 80 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 80 := by
  rw [frame, BitVec.toNat_add]
  change (s.sp.toNat + 18446744073709551536) % 2^64 = s.sp.toNat - 80
  have bound := s.sp.isLt
  omega

theorem sp_ok {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : (frame s).toNat % 16 = 0 := by
  rw [frame_nat s e.frameExtent]
  have fits := e.frameExtent
  have aligned := e.alignedStack
  omega

omit placement in
private theorem pc_next (base : Val) (i : Nat) : site base i + 4#64 = site base (i+1) := by
  simp only [site, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]


theorem initial_spill (base : Val) (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (frame s) 8 = true) (w1 : s.mem.canWrite (frame s + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64
        (frame s + 8) (s.readReg64 .lr))).writeReg64 .sp (frame s)).advancePC := by
  simp only [frame] at w0 w1 ⊢
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem descriptor_spill (base : Val) (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 16#64) 8 = true) (w1 : s.mem.canWrite (s.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[6]! s =
      (s.setMem ((s.mem.write64 (s.sp + 16) (s.readReg64 x4)).write64
        (s.sp + 16 + 8) (s.readReg64 x5))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem load_start (base : Val) (s : State)
    (grant : s.mem.canRead (node s + 1328#64) 8 = true) :
    (program base).evalInst instructions[4]! s = load s x4 (node s + 1328) := by
  simp [instructions, load, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg]

theorem load_count (base : Val) (s : State)
    (grant : s.mem.canRead (node s + 1336#64) 8 = true) :
    (program base).evalInst instructions[5]! s = load s x5 (node s + 1336) := by
  simp [instructions, load, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg]

theorem store_stride (base : Val) (s : State)
    (aligned : s.spAligned = true) (grant : s.mem.canWrite (s.readReg64 .sp + 32#64) 8 = true) :
    (program base).evalInst instructions[8]! s = store s (s.sp + 32) (s.readReg64 x4) := by
  simp [instructions, store, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, aligned, grant, Memory.writeSized]
  rfl

theorem open_frame (base : Val) (s : State) :
    (program base).evalInst instructions[1]! s = write s .x29 s.sp :=
  by
    simp [instructions, write, Program.evalInst, execInstWithSvc, execAddSubImm,
      State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
    rfl

theorem argument_spill (base : Val) (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 40#64) 8 = true)
    (w1 : s.mem.canWrite (s.sp + 40#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[2]! s =
      (s.setMem ((s.mem.write64 (s.sp + 40) (s.readReg64 .x0)).write64
        (s.sp + 40 + 8) (s.readReg64 x2))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem swap_input (base : Val) (s : State) :
    (program base).evalInst instructions[3]! s = write s x2 (s.readReg64 .x1) := by
  simp [instructions, Program.evalInst, execInstWithSvc, execLogicalShift, write,
    State.readReg, State.writeReg, State.readReg64, evalLogical, shiftVal, shift64]

theorem stride_constant (base : Val) (s : State) :
    (program base).evalInst instructions[7]! s = write s x4 184 := rfl

theorem descriptor_arg (base : Val) (s : State) :
    (program base).evalInst instructions[9]! s = write s .x1 (s.sp + 16) :=
  by
    simp [instructions, write, Program.evalInst, execInstWithSvc, execAddSubImm,
      State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
    rw [BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.add_comm, State.readReg64]

theorem temporary_arg (base : Val) (s : State) :
    (program base).evalInst instructions[10]! s = write s x3 (s.sp + 56) := by
  simp [instructions, write, Program.evalInst, execInstWithSvc, execAddSubImm,
    State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.add_comm, State.readReg64]

private theorem branch (base : Val) (s : State) (atPC : s.pc = site base 11) :
    (program base).evalInst instructions[11]! s =
      (s.writeReg64 .lr (site base 12)).setPC (leaf base) := by
  change (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + callDelta) = _
  rw [atPC, call_target, site, site, BitVec.add_assoc]
  rfl

omit placement in
private theorem spent2 (s : State) : spent s 2 = spill s (spill s s.mem 0) 1 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
omit placement in
private theorem spent3 (s : State) : spent s 3 = spill s (spent s 2) 5 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
omit placement in
private theorem spent4 (s : State) : spent s 4 = spill s (spent s 3) 6 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
omit placement in
private theorem spent5 (s : State) : spent s 5 = spill s (spent s 4) 2 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
omit placement in
private theorem spent6 (s : State) : spent s 6 = spill s (spent s 5) 3 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
omit placement in
private theorem spent7 (s : State) : spent s 7 = spill s (spent s 6) 4 := by
  simp only [spent, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]

omit placement in
private theorem slot0 (s : State) : slot s 0 = frame s := by
  change frame s + 0#64 = frame s
  exact BitVec.add_zero _
omit placement in
private theorem slot1 (s : State) : slot s 1 = frame s + 8#64 := rfl
omit placement in
private theorem slot2 (s : State) : slot s 2 = frame s + 16#64 := rfl
omit placement in
private theorem slot3 (s : State) : slot s 3 = frame s + 24#64 := rfl
omit placement in
private theorem slot4 (s : State) : slot s 4 = frame s + 32#64 := rfl

omit placement in
private theorem slot5 (s : State) : slot s 5 = frame s + 40#64 := rfl
omit placement in
private theorem slot6 (s : State) : slot s 6 = frame s + 48#64 := rfl

attribute [local irreducible] spent
attribute [local simp] slot0 slot1 slot2 slot3 slot4 slot5 slot6

private theorem running (base : Val) (s : State) (i : Nat) (h : s.status = .Running) :
    (setup base s i).status = .Running := by
  unfold setup
  split <;> exact h

private theorem initial {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base s (setup base s 1) (site base 0, [(slot s 0, 8, true), (slot s 1, 8, true)]) := by
  have w0 : s.mem.canWrite (frame s) 8 = true := by simpa using e.stackWrite 0
  have w1 : s.mem.canWrite (frame s + 8#64) 8 = true := e.stackWrite 1
  apply retireAt 0 e.wrapper e.running (by simpa [site] using e.entryPC)
  · as_aux_lemma =>
    refine ⟨?_, fun _ => (sp_alignment s).mpr e.alignedStack⟩
    intro a n w seen
    change (a, n, w) ∈ [(frame s, 8, true), (frame s + 8#64, 8, true)] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
    rcases seen with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w0
    · exact w1
  · have effect := initial_spill base s ((sp_alignment s).mpr e.alignedStack) w0 w1
    refine effect.trans ?_
    have address : s.pc + 4#64 = site base 1 := by rw [e.entryPC]; rfl
    have mem : ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64
        (frame s + 8) (s.readReg64 .lr)) = spent s 2 := by
      rw [spent2]
      simp only [spill, slot0, slot1, saved]
      exact Eq.refl _
    have shape (p : State) (m : Memory) (v : Val) :
        ((p.setMem m).writeReg64 .sp v).advancePC =
          { p with mem := m, sp := v, pc := p.pc + 4#64 } := by
      cases p
      rfl
    exact (congrArg (fun m => ((s.setMem m).writeReg64 .sp (frame s)).advancePC) mem).trans
      ((shape _ _ _).trans (congrArg (fun pc => { s with mem := spent s 2, sp := frame s, pc }) address))
  · as_aux_lemma =>
    simp [observed, instructions, evalAddrMode, frame, site, e.entryPC, State.readReg64]

private theorem setup_sp {base : Val} {s : State} {i : Nat} (positive : i ≠ 0) :
    (setup base s i).sp = frame s := by
  unfold setup
  simp [positive]

private theorem setup_align {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {i : Nat} (positive : i ≠ 0) :
    (setup base s i).spAligned = true :=
  (sp_alignment _).mpr (by rw [setup_sp positive]; exact sp_ok e)


omit placement in
private theorem stack_addr (s : State) : frame s + 16#64 + 8#64 = frame s + 24#64 := by
  simp only [BitVec.add_assoc]
  rfl

private theorem stack_prefix_sp (base : Val) (s : State) (i : Nat) (positive : i ≠ 0) :
    (setup base s i).readReg64 .sp = frame s :=
  setup_sp positive

private theorem stage {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (i : Nat) (memStage : Nat) (bound : i < 24)
    (memory : (setup base s i).mem = spent s memStage)
    (atPC : (setup base s i).pc = site base i) (event : Access)
    (permit : granted (setup base s i) instructions[i]!)
    (effect : (program base).evalInst instructions[i]! (setup base s i) = setup base s (i + 1))
    (observation : observed (setup base s i) instructions[i]! = event) :
    Step base (setup base s i) (setup base s (i + 1)) event :=
  retireAt ⟨i, bound⟩ (by rw [memory]; exact spent_loaded e memStage) (running base s i e.running)
    atPC permit effect observation

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write

set_option linter.unusedSimpArgs false in
private theorem stage1 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 1) (setup base s 2) (site base 1, []) := by
  apply stage e 1 2 (by decide) rfl rfl _
  · as_aux_lemma =>
    simp [granted, observed, instructions]
  · as_aux_lemma =>
    rw [open_frame]
    change ((setup base s 1).writeReg64 .x29 (setup base s 1).sp).setPC
      (site base 1 + 4#64) = _
    rw [pc_next, show (setup base s 1).sp = (frame s) by rfl]
    simp only [setup, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, State.writeReg64, State.setPC,
      show (29#5 == 31#5) = false by decide, Bool.false_eq_true, if_false]
  · as_aux_lemma =>
    rfl

set_option linter.unusedSimpArgs false in
private theorem stage2 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 2) (setup base s 3)
      (site base 2, [(slot s 5, 8, true), (slot s 6, 8, true)]) := by
  have aligned := setup_align e (i := 2) (by decide)
  have addr : frame s + 40#64 + 8#64 = frame s + 48#64 := by
    simp only [BitVec.add_assoc]
    rfl
  have w5 : (spent s 2).canWrite (slot s 5) 8 = true :=
    (spent_canWrite s 2 _ _).trans (e.stackWrite 5)
  have w6 : (spent s 2).canWrite (slot s 6) 8 = true :=
    (spent_canWrite s 2 _ _).trans (e.stackWrite 6)
  apply stage e 2 2 (by decide) rfl rfl _
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w seen
    simp [observed, instructions, evalAddrMode, setup, addr] at seen
    rcases seen with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w5
    · exact w6
  · have effect := argument_spill base (setup base s 2) aligned w5
      (by rw [setup_sp (by decide : 2 ≠ 0), addr]; exact w6)
    refine effect.trans ?_
    have mem : ((spent s 2).write64 (slot s 5) (saved s 5)).write64
        (slot s 6) (saved s 6) = spent s 4 := by rw [spent4, spent3]; rfl
    change ((setup base s 2).setMem (((spent s 2).write64 (slot s 5) (saved s 5)).write64
      (frame s + 40#64 + 8#64) (saved s 6))).setPC (site base 2 + 4#64) = _
    rw [addr, ← slot6, mem, pc_next]
    rfl
  · simp [observed, instructions, evalAddrMode, setup, addr]

set_option linter.unusedSimpArgs false in
private theorem stage3 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 3) (setup base s 4) (site base 3, []) := by
  apply stage e 3 4 (by decide) rfl rfl _
  · as_aux_lemma =>
    simp [granted, observed, instructions]
  · as_aux_lemma =>
    rw [swap_input]
    change ((setup base s 3).writeReg64 x2 ((setup base s 3).readReg64 .x1)).setPC
      (site base 3 + 4#64) = _
    rw [pc_next, show ((setup base s 3).readReg64 .x1) = (input s) by rfl]
    rfl
  · as_aux_lemma =>
    rfl

private theorem observed_load4 (s : State) :
    (observed s instructions[4]!).2 = [(node s + 1328#64, 8, false)] := rfl

private theorem observed_load5 (s : State) :
    (observed s instructions[5]!).2 = [(node s + 1336#64, 8, false)] := rfl

set_option linter.unusedSimpArgs false in
private theorem stage4 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 4) (setup base s 5) (site base 4, [(node s + 1328#64, 8, false)]) := by
  have ok : (setup base s 4).mem.canRead (node (setup base s 4) + 1328#64) 8 = true :=
    spent_canRead s 4 _ _ (start_read e)
  apply stage e 4 4 (by decide) rfl rfl _
  · as_aux_lemma =>
    refine ⟨?_, ?_⟩
    · intro a n w seen
      rw [observed_load4] at seen
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
      rcases seen with ⟨rfl, rfl, rfl⟩
      exact ok
    · simp [instructions, AddrMode.baseReg]
  · have effect := load_start base (setup base s 4) ok
    refine effect.trans ?_
    have read : (setup base s 4).mem.read64 (node (setup base s 4) + 1328#64) =
        saved s 2 := (after_read e 4).1
    change ((setup base s 4).writeReg64 x4
      ((setup base s 4).mem.read64 (node (setup base s 4) + 1328#64))).setPC
      (site base 4 + 4#64) = _
    rw [read, pc_next]
    exact Eq.refl _
  · refine Prod.ext rfl ?_
    exact observed_load4 _

set_option linter.unusedSimpArgs false in
private theorem stage5 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 5) (setup base s 6) (site base 5, [(node s + 1336#64, 8, false)]) := by
  have ok : (setup base s 5).mem.canRead (node (setup base s 5) + 1336#64) 8 = true :=
    spent_canRead s 4 _ _ (count_read e)
  apply stage e 5 4 (by decide) rfl rfl _
  · as_aux_lemma =>
    refine ⟨?_, ?_⟩
    · intro a n w seen
      rw [observed_load5] at seen
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
      rcases seen with ⟨rfl, rfl, rfl⟩
      exact ok
    · simp [instructions, AddrMode.baseReg]
  · have effect := load_count base (setup base s 5) ok
    refine effect.trans ?_
    have read : (setup base s 5).mem.read64 (node (setup base s 5) + 1336#64) =
        saved s 3 := (after_read e 4).2
    change ((setup base s 5).writeReg64 x5
      ((setup base s 5).mem.read64 (node (setup base s 5) + 1336#64))).setPC
      (site base 5 + 4#64) = _
    rw [read, pc_next]
    exact Eq.refl _
  · refine Prod.ext rfl ?_
    exact observed_load5 _

set_option linter.unusedSimpArgs false in
private theorem stage6 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 6) (setup base s 7) (site base 6, [(slot s 2, 8, true), (slot s 3, 8, true)]) := by
  have aligned := setup_align e (i := 6) (by decide)
  have w2 : (spent s 4).canWrite (slot s 2) 8 = true := by
    simpa using (spent_canWrite s 4 (slot s 2) 8).trans (e.stackWrite 2)
  have w3 : (spent s 4).canWrite (slot s 3) 8 = true := by
    simpa using (spent_canWrite s 4 (slot s 3) 8).trans (e.stackWrite 3)
  apply stage e 6 4 (by decide) rfl rfl _
  · as_aux_lemma =>
    refine ⟨?_, fun _ => aligned⟩
    intro a n w seen
    simp [observed, instructions, evalAddrMode, setup, stack_addr] at seen
    rcases seen with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w2
    · exact w3
  · have effect := descriptor_spill base (setup base s 6) aligned w2
      (by rw [setup_sp (by decide : 6 ≠ 0), stack_addr]; exact w3)
    refine effect.trans ?_
    have mem : ((spent s 4).write64 (slot s 2) (saved s 2)).write64
        (slot s 3) (saved s 3) = spent s 6 := by rw [spent6, spent5]; rfl
    change ((setup base s 6).setMem (((spent s 4).write64 (slot s 2) (saved s 2)).write64
      (frame s + 16#64 + 8#64) (saved s 3))).setPC (site base 6 + 4#64) = _
    rw [stack_addr, ← slot3, mem, pc_next]
    exact Eq.refl _
  · as_aux_lemma =>
    simp [observed, instructions, evalAddrMode, setup, stack_addr]

set_option linter.unusedSimpArgs false in
private theorem stage7 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 7) (setup base s 8) (site base 7, []) := by
  apply stage e 7 6 (by decide) rfl rfl _
  · as_aux_lemma =>
    simp [granted, observed, instructions]
  · as_aux_lemma =>
    rw [stride_constant]
    simp [setup, write, pc_next]
    funext i
    by_cases r4 : i = 4#5 <;> by_cases r5 : i = 5#5 <;> simp_all
  · as_aux_lemma =>
    rfl

set_option linter.unusedSimpArgs false in
private theorem stage8 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 8) (setup base s 9) (site base 8, [(slot s 4, 8, true)]) := by
  have aligned := setup_align e (i := 8) (by decide)
  have w4 : (spent s 6).canWrite (slot s 4) 8 = true := by
    simpa using (spent_canWrite s 6 (slot s 4) 8).trans (e.stackWrite 4)
  apply stage e 8 6 (by decide) rfl rfl _
  · as_aux_lemma =>
    refine ⟨?_, fun _ => aligned⟩
    intro a n w seen
    simp [observed, instructions, evalAddrMode, setup, stack_addr] at seen
    rcases seen with ⟨rfl, rfl, rfl⟩
    exact w4
  · have effect := store_stride base (setup base s 8) aligned w4
    refine effect.trans ?_
    have mem : (spent s 6).write64 (slot s 4) 184#64 = spent s 7 := by rw [spent7]; rfl
    change ((setup base s 8).setMem ((spent s 6).write64 (slot s 4) 184#64)).setPC
      (site base 8 + 4#64) = _
    rw [mem, pc_next]
    exact Eq.refl _
  · as_aux_lemma =>
    simp [observed, instructions, evalAddrMode, setup, stack_addr]

set_option linter.unusedSimpArgs false in
private theorem stage9 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 9) (setup base s 10) (site base 9, []) := by
  apply stage e 9 7 (by decide) rfl rfl _
  · as_aux_lemma =>
    simp [granted, observed, instructions]
  · as_aux_lemma =>
    rw [descriptor_arg]
    change ((setup base s 9).writeReg64 .x1 ((setup base s 9).sp + 16#64)).setPC
      (site base 9 + 4#64) = _
    rw [pc_next, show ((setup base s 9).sp + 16#64) = (slot s 2) by rfl]
    rfl
  · as_aux_lemma =>
    rfl

set_option linter.unusedSimpArgs false in
private theorem stage10 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 10) (setup base s 11) (site base 10, []) := by
  apply stage e 10 7 (by decide) rfl rfl _
  · simp [granted, observed, instructions]
  · rw [temporary_arg]
    change ((setup base s 10).writeReg64 x3 ((setup base s 10).sp + 56#64)).setPC
      (site base 10 + 4#64) = _
    rw [pc_next, show ((setup base s 10).sp + 56#64) = (slot s 7) by rfl]
    rfl
  · rfl

set_option linter.unusedSimpArgs false in
private theorem stage11 {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Step base (setup base s 11) (setup base s 12) (site base 11, []) := by
  apply stage e 11 7 (by decide) rfl rfl _
  · as_aux_lemma =>
    simp [granted, observed, instructions]
  · as_aux_lemma =>
    have effect := branch base (setup base s 11) rfl
    have shape (p : State) (pc target : Val) :
        (p.writeReg64 .lr pc).setPC target = { p with regs := p.regs.write 30#5 pc, pc := target } := by
      cases p
      rfl
    exact effect.trans (shape _ _ _)
  · as_aux_lemma =>
    rfl

theorem setup_steps {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : Retires base (setupTrace base s) s (ready base s) :=
  .next (initial e) (.next (stage1 e) (.next (stage2 e) (.next (stage3 e)
    (.next (stage4 e) (.next (stage5 e) (.next (stage6 e) (.next (stage7 e)
    (.next (stage8 e) (.next (stage9 e) (.next (stage10 e) (.next (stage11 e) (.done _))))))))))))


theorem ready_status (base : Val) (s : State) : (ready base s).status = s.status := rfl

end Libp2p.Peer.ARM64
