import Proofs.GossipInReadyARM64Stream

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open VarintLength.ARM64 (ambient)

set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

structure StreamReturned (base : Addr) (s t : State) : Prop where
  pc : t.pc = streamResume base
  sp : t.sp = frame s
  running : t.status = s.status
  memory : t.mem = streamMemory s

theorem frameAligned {base : Addr} {s : State} (e : Entry base s) :
    (frame s).toNat % 16 = 0 := by
  rw [frame_nat s e.stackExtent]
  have := e.stackAligned
  have := e.stackExtent
  omega

theorem nextSite (base : Addr) (i : Nat) : site base i + 4#64 = site base (i + 1) := by
  simp [site, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

def streamFieldAddress (s : State) : Addr :=
  address (stateAddr s) ((input s).streamOffset.toNat + streamPeerField)

def between (base : Addr) (s t : State) (i : Nat) : State :=
  if i = 0 then t else
  let u := t.writeReg64 .x0 (stateAddr s) |>.writeReg64 x1
    (if 6 ≤ i then slot s 5 else queryAddr s)
  let u := if i = 2 then u.writeReg64 x9 (input s).streamOffset else u
  let u := if i = 3 then u.writeReg64 x9 (stateAddr s + (input s).streamOffset) else u
  let u := if 4 ≤ i then u.writeReg64 x9 (input s).peerIndex else u
  let u := if 5 ≤ i then u.setMem (peerSetupMemory s) else u
  let u := if 7 ≤ i then u.writeReg64 x2 (slot s 6) else u
  let u := if 8 ≤ i then u.writeReg64 .lr (peerResume base) else u
  u.setPC (if 8 ≤ i then peerEntry base else site base (5 + i))

def peerReady (base : Addr) (s t : State) : State := between base s t 8

private theorem readPair (base : Addr) (s : State) (offset : Addr) (a b : Reg)
    (align : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + offset) 8 = true)
    (r1 : s.mem.canRead (s.sp + offset + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset .sp offset)) s =
      (((s.writeReg64 a (s.mem.read64 (s.sp + offset))).writeReg64 b
        (s.mem.read64 (s.sp + offset + 8#64))).advancePC) := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    checkRegSPAligned, AddrMode.baseReg, align, State.readReg64, r0, r1, Memory.readSized, State.writeReg]

private theorem between0 {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) :
    Step base t (between base s t 1) (wrapperAccess base s 5) := by
  have mem : t.mem = frameMemory s 5 := r.memory.trans (frame_stage s).2.1.symm
  have g0 : t.mem.canRead (t.sp + 16#64) 8 = true := by
    rw [mem, r.sp]
    exact frame_canRead s 5 _ _ (e.stackReadable 2)
  have g1 : t.mem.canRead (t.sp + 16#64 + 8#64) 8 = true := by
    rw [mem, r.sp, BitVec.add_assoc]
    exact frame_canRead s 5 _ _ (e.stackReadable 3)
  have aligned := (sp_alignment t).mpr (r.sp ▸ frameAligned e)
  have pc : t.pc = site base 5 := r.pc
  apply wrapper_step 5 (mem ▸ frameImage e 5) (r.running.trans e.running) pc
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(t.sp + 16#64, 8, false), (t.sp + 16#64 + 8#64, 8, false)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  · change (program base).evalInst (.ldp .W64 false .x0 x1 (.Offset .sp 16#64)) t = _
    rw [readPair base t _ _ _ aligned g0 g1, mem, r.sp, BitVec.add_assoc]
    have state : (frameMemory s 5).read64 (frame s + 16#64) = stateAddr s :=
      frame_read_word s 5 [0, 1] [3, 4] 2 rfl (by decide)
    have query : (frameMemory s 5).read64 (frame s + 24#64) = queryAddr s :=
      frame_read_word s 5 [0, 1, 2] [4] 3 rfl (by decide)
    rw [state, show 16#64 + 8#64 = 24#64 from rfl, query]
    change (t.writeReg64 .x0 (stateAddr s) |>.writeReg64 x1 (queryAddr s) |>.setPC
      (t.pc + 4#64)) = _
    rw [pc, nextSite]
    rfl
  · change (t.pc, [(t.sp + 16#64, 8, false), (t.sp + 16#64 + 8#64, 8, false)]) = _
    rw [pc, r.sp, BitVec.add_assoc]
    rfl

theorem fixedLoad (base : Addr) (s : State) (dst src : Reg) (offset : Addr)
    (noSP : src ≠ .sp) (grant : s.mem.canRead (s.readReg64 src + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset src offset)) s =
      (s.writeReg64 dst (s.mem.read64 (s.readReg64 src + offset))).advancePC := by
  cases src with
  | sp => exact False.elim (noSP rfl)
  | xzr =>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg]
  | gpr i =>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg]

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write

private theorem between1 {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) :
    Step base (between base s t 1) (between base s t 2) (wrapperAccess base s 6) := by
  let u := between base s t 1
  have mem : u.mem = frameMemory s 5 := r.memory.trans (frame_stage s).2.1.symm
  have addr : u.readReg64 x1 + 0#64 = queryAddr s := BitVec.add_zero _
  have grant : u.mem.canRead (u.readReg64 x1 + 0#64) 8 = true := by
    rw [addr, mem]
    exact frame_canRead s 5 _ _ e.queryReadable
  have read : u.mem.read64 (u.readReg64 x1 + 0#64) = (input s).streamOffset := by
    rw [addr, mem]
    exact (frame_agree s 5 e.queryFrame).read64
  apply wrapper_step (s := u) 6 (mem ▸ frameImage e 5) (r.running.trans e.running) (by rfl)
  · refine ⟨?_, fun h => nomatch h⟩
    intro a n w member
    change (a, n, w) ∈ [(u.readReg64 x1 + 0#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset x1 0#64)) u = _
    rw [fixedLoad base u _ _ _ (by decide) grant, read]
    simp [u, between, nextSite, x9]
    all_goals funext i; by_cases h : i = (9#5) <;> simp [h]
  · change (u.pc, [(u.readReg64 x1 + 0#64, 8, false)]) = _
    rw [addr]
    rfl

private theorem between2 {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) :
    Step base (between base s t 2) (between base s t 3) (wrapperAccess base s 7) := by
  let u := between base s t 2
  have mem : u.mem = frameMemory s 5 := r.memory.trans (frame_stage s).2.1.symm
  apply wrapper_step (s := u) 7 (mem ▸ frameImage e 5) (r.running.trans e.running) (by rfl)
  · exact ⟨by intro a n w h; exact False.elim (List.not_mem_nil h), trivial⟩
  · change (program base).evalInst instructions[7]! u = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
      AddWithCarry64, shiftVal, u, between, State.writeReg, State.readReg, x9, nextSite]
    funext i
    by_cases h : i = (9#5)
    · rw [if_pos h, if_pos h, BitVec.setWidth_add _ _ (by decide)]
      simp [BitVec.add_comm, shift64]
    · simp [h]
  · rfl

private theorem between3 {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) :
    Step base (between base s t 3) (between base s t 4) (wrapperAccess base s 8) := by
  let u := between base s t 3
  have mem : u.mem = frameMemory s 5 := r.memory.trans (frame_stage s).2.1.symm
  have addr : u.readReg64 x9 + 56#64 = streamFieldAddress s := by
    change (stateAddr s + (input s).streamOffset) + 56#64 =
      stateAddr s + BitVec.ofNat 64 ((input s).streamOffset.toNat + 56)
    rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have fits := streamPeerWithin e.layout
  have grant : u.mem.canRead (u.readReg64 x9 + 56#64) 8 = true := by
    rw [addr, mem]
    exact frame_canRead s 5 _ _ (e.stateReadable _ _ fits)
  have read : u.mem.read64 (u.readReg64 x9 + 56#64) = (input s).peerIndex := by
    rw [addr, mem]
    exact (frame_agree s 5 (stateSlice e fits)).read64
  apply wrapper_step (s := u) 8 (mem ▸ frameImage e 5) (r.running.trans e.running) (by rfl)
  · refine ⟨?_, fun h => nomatch h⟩
    intro a n w member
    change (a, n, w) ∈ [(u.readReg64 x9 + 56#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset x9 56#64)) u = _
    rw [fixedLoad base u _ _ _ (by decide) grant, read]
    simp [u, between, nextSite, x9]
    all_goals funext i; by_cases h : i = (9#5) <;> simp [h]
  · change (u.pc, [(u.readReg64 x9 + 56#64, 8, false)]) = _
    rw [addr]
    rfl


private theorem between4 {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) :
    Step base (between base s t 4) (between base s t 5) (wrapperAccess base s 9) := by
  let u := between base s t 4
  have mem : u.mem = frameMemory s 5 := r.memory.trans (frame_stage s).2.1.symm
  have sp : u.sp = frame s := r.sp
  have aligned := (sp_alignment u).mpr (sp ▸ frameAligned e)
  have grant : u.mem.canWrite (u.sp + 40#64) 8 = true := by
    rw [mem, sp, frame_canWrite]
    exact e.stackWritable 5
  apply wrapper_step (s := u) 9 (mem ▸ frameImage e 5) (r.running.trans e.running) (by rfl)
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(u.sp + 40#64, 8, true)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.str .X64 x9 (.Offset .sp 40#64)) u = _
    have peer : u.readReg64 x9 = (input s).peerIndex := rfl
    have stepMem : u.mem.write64 (u.sp + 40#64) (u.readReg64 x9) = peerSetupMemory s := by
      rw [mem, sp, peer, (frame_stage s).2.1]
      rfl
    have exec : (program base).evalInst (.str .X64 x9 (.Offset .sp 40#64)) u =
        (u.setMem (u.mem.write64 (u.sp + 40#64) (u.readReg64 x9))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, aligned, grant, Memory.writeSized]
    rw [exec, stepMem]
    simp [u, between, nextSite]
  · change (u.pc, [(u.sp + 40#64, 8, true)]) = _
    rw [sp]
    rfl

private theorem between5 {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) :
    Step base (between base s t 5) (between base s t 6) (wrapperAccess base s 10) := by
  let u := between base s t 5
  have mem : u.mem = frameMemory s 6 := (frame_stage s).2.2.1.symm
  apply wrapper_step (s := u) 10 (mem ▸ frameImage e 6) (r.running.trans e.running) (by rfl)
  · exact ⟨by intro a n w h; exact False.elim (List.not_mem_nil h), trivial⟩
  · change (program base).evalInst (.addSubImm .W64 .ADD x1 .sp 40 false) u = _
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, AddWithCarry64,
      State.readReg, State.writeReg, u, between, r.sp, slot, x1, nextSite]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
    all_goals funext i; split <;> rename_i h <;> simp [h]
  · rfl

private theorem between6 {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) :
    Step base (between base s t 6) (between base s t 7) (wrapperAccess base s 11) := by
  let u := between base s t 6
  have mem : u.mem = frameMemory s 6 := (frame_stage s).2.2.1.symm
  apply wrapper_step (s := u) 11 (mem ▸ frameImage e 6) (r.running.trans e.running) (by rfl)
  · exact ⟨by intro a n w h; exact False.elim (List.not_mem_nil h), trivial⟩
  · change (program base).evalInst (.addSubImm .W64 .ADD x2 .sp 48 false) u = _
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, AddWithCarry64,
      State.readReg, State.writeReg, u, between, r.sp, slot, x2, nextSite]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
    all_goals funext i; split <;> rename_i h <;> simp [h]
  · rfl

private theorem between7 {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) :
    Step base (between base s t 7) (peerReady base s t) (wrapperAccess base s 12) := by
  let u := between base s t 7
  have mem : u.mem = frameMemory s 6 := (frame_stage s).2.2.1.symm
  apply wrapper_step (s := u) 12 (mem ▸ frameImage e 6) (r.running.trans e.running) (by rfl)
  · exact ⟨by intro a n w h; exact False.elim (List.not_mem_nil h), trivial⟩
  · change (program base).evalInst (.bl (-9856)) u = _
    have target := peer_target base
    simp [Program.evalInst, execInstWithSvc, u, peerReady, between, peerResume, site] at target ⊢
    simpa [BitVec.add_assoc] using target
  · rfl

theorem between_run {base : Addr} {s t : State} (e : Entry base s)
    (r : StreamReturned base s t) :
    Retires base ([5, 6, 7, 8, 9, 10, 11, 12].map (wrapperAccess base s)) t (peerReady base s t) :=
  .next (between0 e r) (.next (between1 e r) (.next (between2 e r) (.next (between3 e r)
    (.next (between4 e r) (.next (between5 e r) (.next (between6 e r) (.next (between7 e r) (.done _))))))))

end Libp2p.GossipInReady.ARM64
