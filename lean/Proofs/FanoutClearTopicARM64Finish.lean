import Proofs.FanoutClearTopicARM64Iterate

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)

set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

theorem scanPrefix {base : Addr} {s : State} (e : Entry base s) (n : Nat)
    (valid : n ≤ (input s).peers) :
    ∃ u, Retires base ((List.range n).flatMap (iteration base s)) (scanStart base s) u ∧
      Header base s u n := by
  induction n with
  | zero => exact ⟨scanStart base s, .done _, startHeader e⟩
  | succ n ih =>
    obtain ⟨t, segment, h⟩ := ih (by omega)
    obtain ⟨u, row, h'⟩ := oneIteration e h (by omega)
    refine ⟨u, ?_, h'⟩
    rw [List.range_succ, List.flatMap_append]
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using segment.append row

def leaving (base : Addr) (s t : State) : State :=
  (compared base s t (input s).peers).setPC (site base 28)

def success (base : Addr) (s t : State) : State :=
  ((leaving base s t).writeReg64 .x0 0).setPC (site base 29)

theorem leaveAtEnd {base : Addr} {s t : State} (e : Entry base s)
    (h : Header base s t (input s).peers) :
    Retires base ([8,9,10].map (access base s 0)) t (leaving base s t) := by
  have out : Step base (compared base s t (input s).peers) (leaving base s t) (access base s 0 10) := by
    simpa [leaving] using branchAtHeader e h
  have read := loadPeerCount e h
  have cmp := comparePeerCount e h
  exact .next read (.next cmp (.next out (.done _)))

theorem statusZero {base : Addr} {s t : State} (e : Entry base s)
    (h : Header base s t (input s).peers) :
    Step base (leaving base s t) (success base s t) (access base s 0 28) := by
  let stage := leaving base s t
  have code : HasImage base stage.mem := by change HasImage base t.mem; exact loopImage e h
  have run := wrapperStep (s := stage) 28 code h.running rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩
  change Step base stage ((program base).evalInst instructions[28]! stage) (access base s 0 28) at run
  have exec : (program base).evalInst instructions[28]! stage = success base s t := by
    change (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) stage = _
    have next : stage.pc + 4#64 = site base 29 := by
      change site base 28 + 4#64 = site base 29
      simp [site, address, BitVec.add_assoc]
    change _ = (stage.writeReg64 .x0 0).setPC (site base 29)
    simp [Program.evalInst, execInstWithSvc, State.advancePC, State.writeReg, State.setPC, next]
  rwa [exec] at run

theorem finishingReadable {base : Addr} {s t : State} (e : Entry base s)
    (h : Header base s t (input s).peers) (i : Fin 6) : t.mem.canRead (slot s i.val) 8 = true := by
  have bound : i.val < 9 := by have := i.isLt; omega
  have stack : Disjoint (slot s i.val) 8 (input s).state (input s).bytes :=
    fun a stk state => e.frameState a (slotInside bound stk) state
  have part : Agree (activeMemory s (input s).peers) (writeWords (spilled s 6) (stateWrites s (input s).peers))
      (slot s i.val) 8 := by
    unfold activeMemory
    split
    · exact fun _ _ => rfl
    · exact (((show Agree _ _ _ _ from fun _ _ => rfl).write64
        (slotApart (by exact i.isLt) (by decide))).write64
        (slotApart (by have := i.isLt; omega) (by decide))).write64
        (slotApart (by have := i.isLt; omega) (by decide))
  rw [h.memory, (part.trans (updatesFrame e.geometry _ h.bounded stack)).canRead]
  have frameReads (m : Memory) (ws : List (Addr × Addr)) (perm : m.canRead (slot s i.val) 8 = true) :
      (writeWords m ws).canRead (slot s i.val) 8 = true := by
    induction ws generalizing m with
    | nil => exact perm
    | cons w rest ih => exact ih _ (MplexHeader.ARM64.Memory.write64_canRead _ _ _ _ _ perm)
  exact frameReads _ _ (e.stackReadable ⟨i.val, bound⟩)

def restoredPeer (base : Addr) (s t : State) : State :=
  (((success base s t).writeReg64 x21 (s.readReg64 x21)).writeReg64 x22 (s.readReg64 x22)).setPC (site base 30)

def restoredState (base : Addr) (s t : State) : State :=
  (((restoredPeer base s t).writeReg64 x19 (s.readReg64 x19)).writeReg64 x20 (s.readReg64 x20)).setPC (site base 31)

def restoredFrame (base : Addr) (s t : State) : State :=
  ((((restoredState base s t).writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
    (s.readReg64 .lr)).setPC (site base 32)

def finished (base : Addr) (s t : State) : State :=
  (restoredFrame base s t).setPC (s.readReg64 .lr)

private theorem loadStackPair {base : Addr} {before : State} (i : Fin 33) (a b : Reg)
    (offset first second next : Addr) (decodes : instructions[i.val]! = .ldp .W64 false a b (.Offset .sp offset))
    (pc : before.pc = site base i.val) (returns : before.pc + 4#64 = next)
    (aligned : before.spAligned = true)
    (read0 : before.mem.canRead (before.sp + offset) 8 = true)
    (read1 : before.mem.canRead (before.sp + offset + 8#64) 8 = true)
    (word0 : before.mem.read64 (before.sp + offset) = first)
    (word1 : before.mem.read64 (before.sp + offset + 8#64) = second)
    (run : before.status = .Running) (image : HasImage base before.mem) :
    Step base before (((before.writeReg64 a first).writeReg64 b second).setPC next)
      (site base i.val, [(before.sp+offset, 8, false), (before.sp+offset+8#64, 8, false)]) := by
  have obs : observed before instructions[i.val]! =
      (site base i.val, [(before.sp+offset, 8, false), (before.sp+offset+8#64, 8, false)]) := by
    rw [decodes]
    change (before.pc, [((evalAddrMode before (.Offset .sp offset)).1,8,false),
      ((evalAddrMode before (.Offset .sp offset)).1 + 8#64,8,false)]) = _
    simp [pc, evalAddrMode, State.readReg64, State.readReg]
  have rights : granted before instructions[i.val]! := by
    constructor
    · intro p n write seen
      change (p,n,write) ∈ (observed before instructions[i.val]!).2 at seen
      rw [obs] at seen
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact read0
      · exact read1
    · rw [decodes]
      exact fun _ => aligned
  have step := wrapperStep i image run pc rights
  change Step base before ((program base).evalInst instructions[i.val]! before) (observed before instructions[i.val]!) at step
  rw [obs, decodes] at step
  have effect : (program base).evalInst (.ldp .W64 false a b (.Offset .sp offset)) before =
      (((before.writeReg64 a first).writeReg64 b second).setPC next) := by
    have pcWrites (state : State) (val : Addr) (reg : Reg) : (state.writeReg64 reg val).pc = state.pc := by
      cases reg <;> rfl
    simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, aligned, State.readReg64, State.readReg, read0, read1,
      Memory.readSized, State.writeReg, word0, word1, State.advancePC, State.setPC]
    have out : (((before.writeReg64 a first).writeReg64 b second).pc + 4#64) = next := by
      rw [pcWrites, pcWrites]
      exact returns
    exact out
  rwa [effect] at step

theorem restorePeerPair {base : Addr} {s t : State} (e : Entry base s)
    (h : Header base s t (input s).peers) :
    Step base (success base s t) (restoredPeer base s t) (access base s 0 29) := by
  let stage := success base s t
  have next : stage.pc + 4#64 = site base 30 := by
    change site base 29 + 4#64 = site base 30
    simp [site, address, BitVec.add_assoc]
  have sp : stage.sp = frame s := h.stack
  have a : stage.sp + 32#64 = slot s 4 := by rw [sp]; rfl
  have b : stage.sp + 32#64 + 8#64 = slot s 5 := by rw [sp, BitVec.add_assoc]; rfl
  have read0 : stage.mem.canRead (stage.sp + 32#64) 8 = true := by rw [a]; exact finishingReadable e h 4
  have read1 : stage.mem.canRead (stage.sp + 32#64 + 8#64) 8 = true := by rw [b]; exact finishingReadable e h 5
  have value0 : stage.mem.read64 (stage.sp + 32#64) = s.readReg64 x21 := by rw [a]; exact savedWord e h 4
  have value1 : stage.mem.read64 (stage.sp + 32#64 + 8#64) = s.readReg64 x22 := by rw [b]; exact savedWord e h 5
  have run := loadStackPair (before := stage) 29 x21 x22 32#64 _ _ _ rfl rfl next
    (frameAligned sp e.stackExtent e.stackAligned) read0 read1 value0 value1 h.running
    (by change HasImage base t.mem; exact loopImage e h)
  rw [b,a] at run
  exact run

theorem restoreStatePair {base : Addr} {s t : State} (e : Entry base s)
    (h : Header base s t (input s).peers) :
    Step base (restoredPeer base s t) (restoredState base s t) (access base s 0 30) := by
  let stage := restoredPeer base s t
  have next : stage.pc + 4#64 = site base 31 := by
    change site base 30 + 4#64 = site base 31
    simp [site, address, BitVec.add_assoc]
  have sp : stage.sp = frame s := h.stack
  have a : stage.sp + 16#64 = slot s 2 := by rw [sp]; rfl
  have b : stage.sp + 16#64 + 8#64 = slot s 3 := by rw [sp, BitVec.add_assoc]; rfl
  have read0 : stage.mem.canRead (stage.sp + 16#64) 8 = true := by rw [a]; exact finishingReadable e h 2
  have read1 : stage.mem.canRead (stage.sp + 16#64 + 8#64) 8 = true := by rw [b]; exact finishingReadable e h 3
  have value0 : stage.mem.read64 (stage.sp + 16#64) = s.readReg64 x19 := by rw [a]; exact savedWord e h 2
  have value1 : stage.mem.read64 (stage.sp + 16#64 + 8#64) = s.readReg64 x20 := by rw [b]; exact savedWord e h 3
  have run := loadStackPair (before := stage) 30 x19 x20 16#64 _ _ _ rfl rfl next
    (frameAligned sp e.stackExtent e.stackAligned) read0 read1 value0 value1 h.running
    (by change HasImage base t.mem; exact loopImage e h)
  rw [b,a] at run
  exact run

theorem restoreFramePair {base : Addr} {s t : State} (e : Entry base s)
    (h : Header base s t (input s).peers) :
    Step base (restoredState base s t) (restoredFrame base s t) (access base s 0 31) := by
  let stage := restoredState base s t
  have pc : stage.pc = site base 31 := rfl
  have next : stage.pc + 4#64 = site base 32 := by rw [pc]; simp [site, address, BitVec.add_assoc]
  have sp : stage.sp = frame s := h.stack
  have a : stage.sp = slot s 0 := by rw [sp]; exact (BitVec.add_zero _).symm
  have b : stage.sp + 8#64 = slot s 1 := by rw [sp]; rfl
  have read0 : stage.mem.canRead stage.sp 8 = true := by rw [a]; exact finishingReadable e h 0
  have read1 : stage.mem.canRead (stage.sp + 8#64) 8 = true := by rw [b]; exact finishingReadable e h 1
  have value0 : stage.mem.read64 stage.sp = s.readReg64 .x29 := by rw [a]; exact savedWord e h 0
  have value1 : stage.mem.read64 (stage.sp + 8#64) = s.readReg64 .lr := by rw [b]; exact savedWord e h 1
  have aligned : stage.spAligned = true := frameAligned sp e.stackExtent e.stackAligned
  have code : HasImage base stage.mem := by change HasImage base t.mem; exact loopImage e h
  have obs : observed stage instructions[31]! = access base s 0 31 := by
    change (site base 31, [(stage.sp,8,false),(stage.sp+8#64,8,false)]) = _
    rw [b,a]
    rfl
  have rights : granted stage instructions[31]! := by
    constructor
    · intro p n write seen
      change (p,n,write) ∈ (observed stage instructions[31]!).2 at seen
      rw [obs] at seen
      simp only [access, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
      rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · rw [← a]; exact read0
      · rw [← b]; exact read1
    · exact fun _ => aligned
  have run := wrapperStep (s := stage) 31 code h.running pc rights
  change Step base stage ((program base).evalInst instructions[31]! stage) (observed stage instructions[31]!) at run
  rw [obs] at run
  have effect : (program base).evalInst instructions[31]! stage = restoredFrame base s t := by
    change (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 80#64)) stage = _
    have eval : (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 80#64)) stage =
        (((stage.writeReg64 .sp (stage.sp + 80#64)).writeReg64 .x29 (stage.mem.read64 stage.sp)).writeReg64 .lr
          (stage.mem.read64 (stage.sp + 8#64))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode, State.readReg64,
        checkRegSPAligned, AddrMode.baseReg, aligned, read0, read1, Memory.readSized, State.writeReg]
    rw [eval, value0, value1, sp]
    have restored : frame s + 80#64 = s.sp := BitVec.sub_add_cancel _ _
    rw [restored]
    change (((stage.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
      (s.readReg64 .lr)).setPC (stage.pc + 4#64) = _
    rw [next]
    rfl
  rwa [effect] at run

theorem returnFinal {base : Addr} {s t : State} (e : Entry base s)
    (h : Header base s t (input s).peers) :
    Step base (restoredFrame base s t) (finished base s t) (access base s 0 32) := by
  let stage := restoredFrame base s t
  have code : HasImage base stage.mem := by change HasImage base t.mem; exact loopImage e h
  exact wrapperStep (s := stage) 32 code h.running rfl
    ⟨by intro a w b h; exact False.elim (List.not_mem_nil h), trivial⟩

theorem serial {base : Addr} {s : State} (e : Entry base s) :
    ∃ t, Retires base (fullTrace base s) s (finished base s t) ∧ Header base s t (input s).peers := by
  obtain ⟨t, loop, h⟩ := scanPrefix e (input s).peers (Nat.le_refl _)
  have out : Retires base ([28,29,30,31,32].map (access base s 0)) (leaving base s t) (finished base s t) :=
    .next (statusZero e h) (.next (restorePeerPair e h) (.next (restoreStatePair e h)
      (.next (restoreFramePair e h) (.next (returnFinal e h) (.done _)))))
  have cleanup := (leaveAtEnd e h).append out
  refine ⟨t, ?_, h⟩
  simpa only [fullTrace, List.append_assoc] using (prelude e).append (loop.append cleanup)

end Libp2p.FanoutClearTopic.ARM64
