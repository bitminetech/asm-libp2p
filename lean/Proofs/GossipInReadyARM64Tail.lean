import Proofs.GossipInReadyARM64Peer

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (ambient write8_allPerm)

set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

structure PeerReturned (base : Addr) (s t : State) : Prop where
  pc : t.pc = peerResume base
  sp : t.sp = frame s
  running : t.status = s.status
  memory : t.mem = peerMemory s

def inboundMemory (s : State) : Memory :=
  (peerMemory s).write64 (input s).inboundAddress (input s).streamIndex

def tailMemory (s : State) (i : Nat) : Memory :=
  if 8 ≤ i then finalMemory s else if 5 ≤ i then inboundMemory s else peerMemory s

def tailState (base : Addr) (s t : State) (i : Nat) : State :=
  if i = 0 then t else
  let u := t.writeReg64 .x0 (if 9 ≤ i then 0 else if 4 ≤ i then address (stateAddr s)
    (input s).peerOffset else stateAddr s)
  let u := if 2 ≤ i then u.writeReg64 x9 (if 7 ≤ i then resetNegotiation
    ((input s).read (input s).flagsAddress) else if 6 ≤ i then
    (input s).read (input s).flagsAddress else (input s).streamIndex) else u
  let u := if 3 ≤ i then u.writeReg64 x10 (BitVec.ofNat 64 (input s).peerOffset) else u
  let u := if 10 ≤ i then
    u.writeReg64 .sp s.sp |>.writeReg64 .x29 (s.readReg64 .x29) |>.writeReg64 .lr (s.readReg64 .lr)
    else u
  (u.setMem (tailMemory s i)).setPC (if 11 ≤ i then s.readReg64 .lr else site base (13 + i))

def finished (base : Addr) (s t : State) : State := tailState base s t 11

theorem inboundSlice {base : Addr} {s : State} (e : Entry base s) :
    ∀ a, Span (input s).inboundAddress 8 a → Span (stateAddr s) (input s).bytes a := by
  intro a h
  exact subspan (peerFieldsWithin e.layout).2 h

theorem flagsSlice {base : Addr} {s : State} (e : Entry base s) :
    ∀ a, Span (input s).flagsAddress 8 a → Span (stateAddr s) (input s).bytes a := by
  intro a h
  exact subspan (peerFieldsWithin e.layout).1 h

theorem tailAgree {base : Addr} {s : State} (e : Entry base s) (i : Nat) {a : Addr} {n : Nat}
    (apart : Disjoint a n (stateAddr s) (input s).bytes) :
    Agree (tailMemory s i) (peerMemory s) a n := by
  have first : Agree (inboundMemory s) (peerMemory s) a n :=
    Agree.write64 (fun _ _ => rfl) (fun p l r => apart p l (inboundSlice e p r))
  unfold tailMemory
  split
  · exact Agree.write64 first (fun p l r => apart p l (flagsSlice e p r))
  · split
    · exact first
    · exact fun _ _ => rfl

theorem tailImage {base : Addr} {s : State} (e : Entry base s) (i : Nat) :
    HasImage base (tailMemory s i) := by
  intro site
  obtain ⟨a, p, w⟩ := frameImage e 7 site
  have agree := (tailAgree e i (fun a c r => e.stateImage a r c)).subspan
    (offset := 4 * site.val) (size := 4) (by have := site.isLt; omega)
  rw [(frame_stage s).2.2.2] at p w
  exact ⟨a, agree.canExec.trans p, agree.read32.trans w⟩

private theorem phase {base : Addr} {s t : State} (r : PeerReturned base s t) (i : Nat) :
    (tailState base s t i).mem = tailMemory s i ∧
    (tailState base s t i).status = s.status := by
  by_cases h : i = 0
  · subst i
    exact ⟨r.memory, r.running⟩
  · simp only [tailState, h, if_false]
    repeat' first | split | constructor | exact r.running | rfl

private theorem beginPC {base : Addr} {s t : State} (r : PeerReturned base s t) (i : Fin 11) :
    (tailState base s t i.val).pc = site base (13 + i.val) := by
  by_cases z : i.val = 0
  · simp only [tailState, z, ↓reduceIte]
    exact r.pc
  · have notDone : ¬ 11 ≤ i.val := by have := i.isLt; omega
    simp only [tailState, z, if_false, notDone]
    rfl

private theorem readWord {base : Addr} {s : State} (e : Entry base s) {i : Nat} (j : StackWord)
    (before after : List StackWord) (order : frameWrites.take 7 = before ++ j :: after)
    (last : j ∉ after) : (tailMemory s i).read64 (slot s j.val) = frameValue s j := by
  have apart : Disjoint (slot s j.val) 8 (stateAddr s) (input s).bytes :=
    fun a f r => e.stateFrame a r (slotInFrame s j f)
  exact (tailAgree e i apart).read64.trans
    ((frame_stage s).2.2.2 ▸ frame_read_word s 7 before after j order last)

private theorem grantRead (s : State) (i : Nat) (a : Addr)
    (permit : s.mem.canRead a 8 = true) : (tailMemory s i).canRead a 8 = true := by
  have base : (peerMemory s).canRead a 8 = true :=
    (frame_stage s).2.2.2 ▸ frame_canRead s 7 a 8 permit
  have first : (inboundMemory s).canRead a 8 = true := write64_canRead _ _ _ _ _ base
  unfold tailMemory
  split
  · exact write64_canRead _ _ _ _ _ first
  · split
    · exact first
    · exact base

private theorem stateCanWrite (s : State) (i : Nat) (a : Addr) :
    (tailMemory s i).canWrite a 8 = s.mem.canWrite a 8 := by
  have h := frame_canWrite s 7 a 8
  rw [(frame_stage s).2.2.2] at h
  unfold tailMemory
  split
  · change ((inboundMemory s).write64 _ _).canWrite a 8 = _
    simpa only [inboundMemory, Memory.write64, Memory.canWrite, write8_allPerm] using h
  · split
    · simpa only [inboundMemory, Memory.write64, Memory.canWrite, write8_allPerm] using h
    · exact h

private theorem readStack (base : Addr) (t : State) (reg : Reg) (off : Addr)
    (aligned : t.spAligned = true) (grant : t.mem.canRead (t.sp + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false reg (.Offset .sp off)) t =
      (t.writeReg64 reg (t.mem.read64 (t.sp + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, aligned, grant, Memory.readSized, State.writeReg, State.readReg64]

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write

private theorem tail0 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 0) (tailState base s t 1) (wrapperAccess base s 13) := by
  let u := tailState base s t 0
  obtain ⟨mem, run⟩ := phase r 0
  have sp : u.sp = frame s := r.sp
  have pc : u.pc = site base 13 := beginPC r 0
  have g : u.mem.canRead (u.sp + 16#64) 8 = true := by
    rw [mem, sp]
    exact grantRead s 0 _ (e.stackReadable 2)
  have aligned := (sp_alignment u).mpr (sp ▸ frameAligned e)
  apply wrapper_step (s := u) 13 (mem ▸ tailImage e 0) (run.trans e.running) pc
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(u.sp + 16#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact g
  · change (program base).evalInst (.ldr .W64 .X64 false .x0 (.Offset .sp 16#64)) u = _
    have same : u.mem.read64 (u.sp + 16#64) = stateAddr s := by
      rw [mem, sp]
      exact readWord e 2 [0, 1] [3, 4, 5, 6] rfl (by decide)
    rw [readStack base u _ _ aligned g, same]
    change (u.writeReg64 .x0 (stateAddr s)).setPC (u.pc + 4#64) = _
    rw [pc, nextSite]
    simp [u, tailState, tailMemory, r.memory, stateAddr]
  · change (u.pc, [(u.sp + 16#64, 8, false)]) = _
    rw [pc, sp]
    rfl

private theorem tail1 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 1) (tailState base s t 2) (wrapperAccess base s 14) := by
  let u := tailState base s t 1
  obtain ⟨mem, run⟩ := phase r 1
  have sp : u.sp = frame s := r.sp
  have pc : u.pc = site base 14 := beginPC r 1
  have g : u.mem.canRead (u.sp + 32#64) 8 = true := by
    rw [mem, sp]
    exact grantRead s 1 _ (e.stackReadable 4)
  have aligned := (sp_alignment u).mpr (sp ▸ frameAligned e)
  apply wrapper_step (s := u) 14 (mem ▸ tailImage e 1) (run.trans e.running) pc
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(u.sp + 32#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact g
  · change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset .sp 32#64)) u = _
    have same : u.mem.read64 (u.sp + 32#64) = (input s).streamIndex := by
      rw [mem, sp]
      exact readWord e 4 [0, 1, 2, 3] [5, 6] rfl (by decide)
    rw [readStack base u _ _ aligned g, same]
    change (u.writeReg64 x9 ((input s).streamIndex)).setPC (u.pc + 4#64) = _
    rw [pc, nextSite]
    simp [u, tailState, tailMemory, mem, x9]
  · change (u.pc, [(u.sp + 32#64, 8, false)]) = _
    rw [pc, sp]
    rfl

private theorem tail2 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 2) (tailState base s t 3) (wrapperAccess base s 15) := by
  let u := tailState base s t 2
  obtain ⟨mem, run⟩ := phase r 2
  have sp : u.sp = frame s := r.sp
  have pc : u.pc = site base 15 := beginPC r 2
  have g : u.mem.canRead (u.sp + 48#64) 8 = true := by
    rw [mem, sp]
    exact grantRead s 2 _ (e.stackReadable 6)
  have aligned := (sp_alignment u).mpr (sp ▸ frameAligned e)
  apply wrapper_step (s := u) 15 (mem ▸ tailImage e 2) (run.trans e.running) pc
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(u.sp + 48#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact g
  · change (program base).evalInst (.ldr .W64 .X64 false x10 (.Offset .sp 48#64)) u = _
    have same : u.mem.read64 (u.sp + 48#64) = BitVec.ofNat 64 (input s).peerOffset := by
      rw [mem, sp]
      exact readWord e 6 [0, 1, 2, 3, 4, 5] [] rfl (by decide)
    rw [readStack base u _ _ aligned g, same]
    change (u.writeReg64 x10 (BitVec.ofNat 64 (input s).peerOffset)).setPC (u.pc + 4#64) = _
    rw [pc, nextSite]
    simp [u, tailState, tailMemory, mem, x10]
  · change (u.pc, [(u.sp + 48#64, 8, false)]) = _
    rw [pc, sp]
    rfl

private theorem tail3 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 3) (tailState base s t 4) (wrapperAccess base s 16) := by
  let u := tailState base s t 3
  obtain ⟨mem, run⟩ := phase r 3
  apply wrapper_step (s := u) 16 (mem ▸ tailImage e 3) (run.trans e.running) (beginPC r 3)
  · exact ⟨by intro a n w h; exact False.elim (List.not_mem_nil h), trivial⟩
  · change (program base).evalInst instructions[16]! u = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, address,
      AddWithCarry64, shiftVal, u, tailState, tailMemory, State.writeReg, State.readReg, x10, nextSite]
    funext i
    by_cases h : i = (0#5)
    · rw [if_pos h, if_pos h, BitVec.setWidth_add _ _ (by decide)]
      simp [BitVec.add_comm, shift64, h]
    · simp [h]
  · rfl

private theorem addField (s : State) (off : Nat) :
    address (stateAddr s) (input s).peerOffset + BitVec.ofNat 64 off =
      address (stateAddr s) ((input s).peerOffset + off) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem recordFields (s : State) :
    Disjoint (input s).flagsAddress 8 (input s).inboundAddress 8 := by
  intro a h g
  obtain ⟨i, hi, bit⟩ := h
  obtain ⟨j, hj, other⟩ := g
  have same := bit.symm.trans other
  unfold Input.flagsAddress Input.inboundAddress address peerFlagsField peerInboundField at same
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_assoc, BitVec.add_assoc] at same
  have cancel := (BitVec.add_right_inj _).mp ((BitVec.add_right_inj _).mp same)
  have n := congrArg BitVec.toNat cancel
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at n
  omega

private theorem flagValue {base : Addr} {s : State} (e : Entry base s) :
    (inboundMemory s).read64 (input s).flagsAddress = (input s).read (input s).flagsAddress := by
  have untouched : (inboundMemory s).read64 (input s).flagsAddress =
      (peerMemory s).read64 (input s).flagsAddress :=
    (Agree.write64 (value := (input s).streamIndex) (fun _ _ => rfl) (recordFields s)).read64
  have this := (frame_agree s 7 (stateSlice e (peerFieldsWithin e.layout).1)).read64
  rw [(frame_stage s).2.2.2] at this
  exact untouched.trans this

theorem fixedStore (base : Addr) (s : State) (src dst : Reg) (offset : Addr)
    (noSP : dst ≠ .sp) (grant : s.mem.canWrite (s.readReg64 dst + offset) 8 = true) :
    (program base).evalInst (.str .X64 src (.Offset dst offset)) s =
      (s.setMem (s.mem.write64 (s.readReg64 dst + offset) (s.readReg64 src))).advancePC := by
  cases dst with
  | sp => exact False.elim (noSP rfl)
  | xzr =>
    simp only [State.readReg64, RegFile.read, BitVec.zero_add, beq_iff_eq] at grant
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.writeSized]
  | gpr i =>
    simp only [State.readReg64, RegFile.read, BitVec.zero_add, beq_iff_eq] at grant
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.writeSized]

private theorem tail4 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 4) (tailState base s t 5) (wrapperAccess base s 17) := by
  let u := tailState base s t 4
  obtain ⟨mem, run⟩ := phase r 4
  have addr : u.readReg64 .x0 + 88#64 = (input s).inboundAddress := addField s 88
  have grant : u.mem.canWrite (u.readReg64 .x0 + 88#64) 8 = true := by
    rw [addr, mem, stateCanWrite]
    exact e.inboundWritable
  have val : u.readReg64 x9 = (input s).streamIndex := rfl
  apply wrapper_step (s := u) 17 (mem ▸ tailImage e 4) (run.trans e.running) (beginPC r 4)
  · refine ⟨?_, fun h => nomatch h⟩
    intro a n w member
    change (a, n, w) ∈ [(u.readReg64 .x0 + 88#64, 8, true)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.str .X64 x9 (.Offset .x0 88#64)) u = _
    rw [fixedStore base u _ _ _ (by decide) grant, addr, val, mem]
    change (u.setMem (tailMemory s 5)).setPC (u.pc + 4#64) = _
    have pc : u.pc = site base 17 := beginPC r 4
    rw [pc, nextSite]
    rfl
  · change (u.pc, [(u.readReg64 .x0 + 88#64, 8, true)]) = _
    rw [addr]
    rfl

private theorem tail7 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 7) (tailState base s t 8) (wrapperAccess base s 20) := by
  let u := tailState base s t 7
  obtain ⟨mem, run⟩ := phase r 7
  have addr : u.readReg64 .x0 + 72#64 = (input s).flagsAddress := addField s 72
  have grant : u.mem.canWrite (u.readReg64 .x0 + 72#64) 8 = true := by
    rw [addr, mem, stateCanWrite]
    exact e.flagsWritable
  have val : u.readReg64 x9 = resetNegotiation ((input s).read (input s).flagsAddress) := rfl
  apply wrapper_step (s := u) 20 (mem ▸ tailImage e 7) (run.trans e.running) (beginPC r 7)
  · refine ⟨?_, fun h => nomatch h⟩
    intro a n w member
    change (a, n, w) ∈ [(u.readReg64 .x0 + 72#64, 8, true)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.str .X64 x9 (.Offset .x0 72#64)) u = _
    rw [fixedStore base u _ _ _ (by decide) grant, addr, val, mem]
    change (u.setMem (tailMemory s 8)).setPC (u.pc + 4#64) = _
    have pc : u.pc = site base 20 := beginPC r 7
    rw [pc, nextSite]
    rfl
  · change (u.pc, [(u.readReg64 .x0 + 72#64, 8, true)]) = _
    rw [addr]
    rfl


private theorem tail5 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 5) (tailState base s t 6) (wrapperAccess base s 18) := by
  let u := tailState base s t 5
  obtain ⟨mem, run⟩ := phase r 5
  have addr : u.readReg64 .x0 + 72#64 = (input s).flagsAddress := addField s 72
  have grant : u.mem.canRead (u.readReg64 .x0 + 72#64) 8 = true := by
    rw [addr, mem]
    exact grantRead s 5 _ (e.stateReadable _ _ (peerFieldsWithin e.layout).1)
  have val : u.mem.read64 (u.readReg64 .x0 + 72#64) = (input s).read (input s).flagsAddress := by
    rw [addr, mem]
    exact flagValue e
  apply wrapper_step (s := u) 18 (mem ▸ tailImage e 5) (run.trans e.running) (beginPC r 5)
  · refine ⟨?_, fun h => nomatch h⟩
    intro a n w member
    change (a, n, w) ∈ [(u.readReg64 .x0 + 72#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset .x0 72#64)) u = _
    have got : (program base).evalInst (.ldr .W64 .X64 false x9 (.Offset .x0 72#64)) u =
        (u.writeReg64 x9 (u.mem.read64 (u.readReg64 .x0 + 72#64))).advancePC := by
      change u.mem.canRead (u.regs.regs 0#5 + 72#64) 8 = true at grant
      simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg]
    rw [got, val]
    simp [u, tailState, nextSite, tailMemory, x9]
    all_goals funext i; by_cases h : i = (9#5) <;> simp [h]
  · change (u.pc, [(u.readReg64 .x0 + 72#64, 8, false)]) = _
    rw [addr]
    rfl

private theorem tail6 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 6) (tailState base s t 7) (wrapperAccess base s 19) := by
  let u := tailState base s t 6
  obtain ⟨mem, run⟩ := phase r 6
  apply wrapper_step (s := u) 19 (mem ▸ tailImage e 6) (run.trans e.running) (beginPC r 6)
  · exact ⟨by intro a n w h; exact False.elim (List.not_mem_nil h), trivial⟩
  · change (program base).evalInst (.logicalImm .W64 .AND x9 x9 0xffffffffffffff8f) u = _
    simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg,
      State.writeReg, u, tailState, tailMemory, x9, resetNegotiation_mask, nextSite]
    all_goals funext i; by_cases h : i = (9#5) <;> simp [h]
  · rfl

private theorem tail8 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 8) (tailState base s t 9) (wrapperAccess base s 21) := by
  let u := tailState base s t 8
  obtain ⟨mem, run⟩ := phase r 8
  apply wrapper_step (s := u) 21 (mem ▸ tailImage e 8) (run.trans e.running) (beginPC r 8)
  · exact ⟨by intro a n w h; exact False.elim (List.not_mem_nil h), trivial⟩
  · change (u.writeReg64 .x0 0).setPC (site base 21 + 4#64) = _
    rw [nextSite]
    simp [u, tailState, tailMemory]
    all_goals funext i; by_cases h : i = (0#5) <;> simp [h]
  · rfl

private theorem tail9 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 9) (tailState base s t 10) (wrapperAccess base s 22) := by
  let u := tailState base s t 9
  obtain ⟨mem, run⟩ := phase r 9
  have sp : u.sp = frame s := r.sp
  have g0 : u.mem.canRead u.sp 8 = true := by
    rw [mem, sp]
    have h := e.stackReadable 0
    change s.mem.canRead (frame s + 0#64) 8 = true at h
    rw [BitVec.add_zero] at h
    exact grantRead s 9 _ h
  have g1 : u.mem.canRead (u.sp + 8#64) 8 = true := by
    rw [mem, sp]
    exact grantRead s 9 _ (e.stackReadable 1)
  have aligned := (sp_alignment u).mpr (sp ▸ frameAligned e)
  have v0 : u.mem.read64 u.sp = s.readReg64 .x29 := by
    rw [mem, sp]
    have h := readWord e (i := 9) 0 [] [1, 2, 3, 4, 5, 6] rfl (by decide)
    change (tailMemory s 9).read64 (frame s + 0#64) = s.readReg64 .x29 at h
    rwa [BitVec.add_zero] at h
  have v1 : u.mem.read64 (u.sp + 8#64) = s.readReg64 .lr := by
    rw [mem, sp]
    exact readWord e 1 [0] [2, 3, 4, 5, 6] rfl (by decide)
  have pc : u.pc = site base 22 := beginPC r 9
  apply wrapper_step (s := u) 22 (mem ▸ tailImage e 9) (run.trans e.running) pc
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(u.sp, 8, false), (u.sp + 8#64, 8, false)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  · change (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 64#64)) u = _
    have eval : (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 64#64)) u =
        (((u.writeReg64 .sp (u.sp + 64#64)).writeReg64 .x29 (u.mem.read64 u.sp)).writeReg64 .lr
          (u.mem.read64 (u.sp + 8#64))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode, State.readReg64,
        checkRegSPAligned, AddrMode.baseReg, aligned, g0, g1, Memory.readSized, State.writeReg]
    rw [eval, v0, v1, sp, show frame s + 64#64 = s.sp from BitVec.sub_add_cancel _ _]
    change (((u.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
      (s.readReg64 .lr)).setPC (u.pc + 4#64) = _
    rw [pc, nextSite]
    rfl
  · change (u.pc, [(u.sp, 8, false), (u.sp + 8#64, 8, false)]) = _
    rw [pc, sp]
    change (_, [(frame s, 8, false), (frame s + 8#64, 8, false)]) =
      (_, [(frame s + 0#64, 8, false), (frame s + 8#64, 8, false)])
    rw [BitVec.add_zero]

private theorem tail10 {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Step base (tailState base s t 10) (finished base s t) (wrapperAccess base s 23) := by
  let u := tailState base s t 10
  obtain ⟨mem, run⟩ := phase r 10
  apply wrapper_step (s := u) 23 (mem ▸ tailImage e 10) (run.trans e.running) (beginPC r 10)
  · exact ⟨by intro a n w h; exact False.elim (List.not_mem_nil h), trivial⟩
  · rfl
  · rfl

theorem tail_run {base : Addr} {s t : State} (e : Entry base s) (r : PeerReturned base s t) :
    Retires base ((List.range 11).map (fun i => wrapperAccess base s (i + 13))) t
      (finished base s t) :=
  .next (tail0 e r) (.next (tail1 e r) (.next (tail2 e r) (.next (tail3 e r) (.next (tail4 e r)
    (.next (tail5 e r) (.next (tail6 e r) (.next (tail7 e r) (.next (tail8 e r)
    (.next (tail9 e r) (.next (tail10 e r) (.done _)))))))))))

end Libp2p.GossipInReady.ARM64
