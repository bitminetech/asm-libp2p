import Proofs.QCloseARM64Setup
import Proofs.ShellAddressARM64Steps

namespace Libp2p.QClose.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (write8_allPerm)
open QEvent.ARM64 (x2)


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def allocated (base : Addr) (s : State) (q : Input) : Memory :=
  QEvent.ARM64.referenceMemory (ready base s q) (reservation q)

def handleAddress (s : State) (q : Input) : Addr :=
  queueWord s (QRoom.headerBytes + q.header.count.toNat + 16)

theorem allocated_full {base : Addr} {s : State} {q : Input}
    (e : Entry base s q) (fits : q.fits) :
    allocated base s q =
      let r := reservation q
      let c := (spent s q 6).write64 (queueWord s 16) (BitVec.ofNat 64 r.newCount)
      let z := c.write64 (queueWord s r.last) 0
      let n := z.write64 (queueWord s r.offset) (BitVec.ofNat 64 size)
      let k := n.write64 (queueWord s (r.offset + 8)) kind
      k.write64 (slot s 4) (BitVec.ofNat 64 r.offset) := by
  have yes := (reservation_fits q e.queueLayout).mpr fits
  simp only [allocated, QEvent.ARM64.referenceMemory, QEvent.reference, yes, if_true,
    QEvent.ARM64.applyChange, QEvent.ARM64.stateAddr, QEvent.ARM64.outputAddr,
    ready_state, ready_offset, ready_memory, queueWord]
  rfl

theorem allocated_empty {base : Addr} {s : State} {q : Input}
    (e : Entry base s q) (fits : ¬ q.fits) : allocated base s q = spent s q 6 := by
  have no : ¬ (reservation q).enough := fun h => fits ((reservation_fits q e.queueLayout).mp h)
  simp only [allocated, QEvent.ARM64.referenceMemory, QEvent.reference, no, if_false, ready_memory]

theorem queue_word_span {s : State} {q : Input} {off : Nat} (fit : off + 8 ≤ q.header.size.toNat) :
    ∀ a, Span (queueWord s off) 8 a → Span (events s) q.header.size.toNat a :=
  fun _ => subspan fit

theorem reserved_bounds {base : Addr} {s : State} {q : Input}
    (e : Entry base s q) (fits : q.fits) :
    16 + 8 ≤ q.header.size.toNat ∧
    (reservation q).offset + 8 ≤ q.header.size.toNat ∧
    (reservation q).offset + 8 + 8 ≤ q.header.size.toNat ∧
    (reservation q).last + 8 ≤ q.header.size.toNat := by
  have enough := (reservation_fits q e.queueLayout).mpr fits
  have h := (reservation q).bounds (reservation_layout q e.queueLayout) enough
  have same : (reservation q).header.size = q.header.size := rfl
  rw [same] at h
  have r := (reservation q).enough_iff (reservation_layout q e.queueLayout) |>.mp enough
  change (reservation q).offset + 32 ≤ q.header.size.toNat at r
  have layout := e.queueLayout.2.1
  unfold QRoom.headerBytes at layout
  omega

theorem reserve_agree {base : Addr} {s : State} {q : Input} (e : Entry base s q)
    {a : Addr} {n : Nat}
    (qs : Disjoint a n (events s) q.header.size.toNat)
    (os : Disjoint a n (slot s 4) 8) :
    Agree (allocated base s q) (spent s q 6) a n := by
  by_cases fits : q.fits
  · rw [allocated_full e fits]
    have ⟨count, size, kind, code⟩ := reserved_bounds e fits
    let r := reservation q
    have outside (i : Nat) (inside : i + 8 ≤ q.header.size.toNat) :
        Disjoint a n (queueWord s i) 8 := fun p left right => qs p left (queue_word_span inside p right)
    exact (Agree.write64 (fun _ _ => rfl) os).trans
      ((Agree.write64 (fun _ _ => rfl) (outside (r.offset + 8) kind)).trans
      ((Agree.write64 (fun _ _ => rfl) (outside r.offset size)).trans
      ((Agree.write64 (fun _ _ => rfl) (outside r.last code)).trans
        (Agree.write64 (fun _ _ => rfl) (outside 16 count)))))
  · rw [allocated_empty e fits]
    exact fun _ _ => rfl

theorem allocated_wrapper {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    HasImage base (allocated base s q) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := spent_wrapper e 6 i
  have wrapperSpan {p : Addr} (within : Span (site base i.val) 4 p) : Span base 68 p :=
    subspan (offset := 4 * i.val) (by have := i.isLt; omega) within
  have agree := reserve_agree e
    (fun p region stored => e.stateWrapper p stored (wrapperSpan region))
    (fun p region stored => e.wrapperFrame p (wrapperSpan region)
      (subspan (offset := 32) (by decide : 32 + 8 ≤ 64) stored))
  exact ⟨aligned, agree.canExec.trans executable, agree.read32.trans word⟩

private theorem spill_grants (m : Memory) (p v a : Addr) (n : Nat) :
    (m.write64 p v).canWrite a n = m.canWrite a n := by
  simp only [Memory.write64, Memory.canWrite, write8_allPerm]

theorem allocated_write (base : Addr) (s : State) (q : Input) (e : Entry base s q)
    (p : Addr) (n : Nat) : (allocated base s q).canWrite p n = s.mem.canWrite p n := by
  by_cases fits : q.fits
  · rw [allocated_full e fits]
    simp only [spill_grants, spent_canWrite]
  · rw [allocated_empty e fits, spent_canWrite]

theorem allocated_read {base : Addr} {s : State} {q : Input} (e : Entry base s q)
    (p : Addr) (n : Nat) (readable : s.mem.canRead p n = true) :
    (allocated base s q).canRead p n = true := by
  by_cases fits : q.fits
  · rw [allocated_full e fits]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _
      (write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _
        (spent_canRead s q 6 _ _ readable)))))
  · rw [allocated_empty e fits]
    exact spent_canRead s q 6 _ _ readable

theorem allocated_slot {base : Addr} {s : State} {q : Input} (e : Entry base s q)
    (i : StackWord) (before after : List StackWord)
    (writes : savedSlots = before ++ i :: after) (out : i ≠ 4) (rest : i ∉ after) :
    (allocated base s q).read64 (slot s i.val) = saved s q i := by
  have agree := reserve_agree e
    (fun p region stored => e.stateFrame p stored
      (subspan (offset := 8 * i.val) (by have := i.isLt; omega) region))
    (slots_disjoint s i 4 out)
  exact agree.read64.trans (saved_word s q before after i writes rest)

theorem allocated_offset {base : Addr} {s : State} {q : Input} (e : Entry base s q)
    (fits : q.fits) :
    (allocated base s q).read64 (slot s 4) = BitVec.ofNat 64 (reservation q).offset := by
  rw [allocated_full e fits]
  exact VarintLength.ARM64.read64_after_write64 _ _ _

def afterHandle (base : Addr) (s t : State) (q : Input) : State :=
  if q.fits then
    let o := t.writeReg64 x2 (BitVec.ofNat 64 (reservation q).offset)
    let a := o.writeReg64 x3 (events s + BitVec.ofNat 64 (reservation q).offset)
    let h := a.writeReg64 x4 q.connection
    (h.setMem (t.mem.write64 (handleAddress s q) q.connection)).setPC (site base 15)
  else t.setPC (site base 15)

private theorem addAddress (p : Addr) (off : Nat) : p + BitVec.ofNat 64 off + 16#64 =
    p + BitVec.ofNat 64 (off + 16) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem addPC (base : Addr) (i : Nat) :
    site base i + 4#64 = site base (i + 1) := by
  unfold site
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem word_pc (s : State) (c : Addr) (r : Reg) (v : Addr) :
    ((s.setPC c).writeReg64 r v).pc = c := by cases r <;> rfl

private theorem wrapper_loaded_after {base : Addr} {s : State} {q : Input}
    (e : Entry base s q) {t : State} (mem : t.mem = allocated base s q) :
    HasImage base (afterHandle base s t q).mem := by
  have loaded := allocated_wrapper e
  by_cases fits : q.fits
  · intro i
    obtain ⟨aligned, executable, word⟩ := loaded i
    have h := connection_fits q fits
    have agree : Agree (afterHandle base s t q).mem (allocated base s q) (site base i.val) 4 := by
      have effect : (afterHandle base s t q).mem =
          (allocated base s q).write64 (handleAddress s q) q.connection := by
        simp [afterHandle, fits, State.setPC, State.setMem, mem]
      rw [effect]
      apply Agree.write64 (fun _ _ => rfl)
      intro a code stored
      exact e.stateWrapper a (queue_word_span h a stored)
        (subspan (offset := 4 * i.val) (by have := i.isLt; omega) code)
    exact ⟨aligned, agree.canExec.trans executable, agree.read32.trans word⟩
  · simp only [afterHandle, fits, if_false]
    exact mem ▸ loaded

theorem loadOffset (base : Addr) (t : State) (h : t.spAligned = true)
    (read : t.mem.canRead (t.sp + 32#64) 8 = true) :
    (program base).evalInst instructions[11]! t =
      (t.writeReg64 x2 (t.mem.read64 (t.sp + 32))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.readReg64, h, read, Memory.readSized, State.writeReg]

theorem loadQueueHandle (base : Addr) (t : State) (h : t.spAligned = true)
    (readQueue : t.mem.canRead (t.sp + 40#64) 8 = true)
    (readHandle : t.mem.canRead (t.sp + 40#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[12]! t =
      ((t.writeReg64 x3 (t.mem.read64 (t.sp + 40))).writeReg64 x4
        (t.mem.read64 (t.sp + 40 + 8))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.readReg64, h, readQueue, readHandle,
    Memory.readSized, State.writeReg]

theorem storeHandle (base : Addr) (t : State) (h : t.mem.canWrite (t.readReg64 x3 + 16) 8 = true) :
    (program base).evalInst instructions[14]! t =
      (t.setMem (t.mem.write64 (t.readReg64 x3 + 16) (t.readReg64 x4))).advancePC := by
  change t.mem.canWrite (t.readReg64 (.gpr 3#5) + 16#64) 8 = true at h
  simp [instructions, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, h, Memory.writeSized, x3]

theorem addr_assemble (base : Addr) (t : State) :
    (program base).evalInst instructions[13]! t =
      (t.writeReg64 x3 (t.readReg64 x3 + t.readReg64 x2)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubShift, State.readReg,
    State.writeReg, evalAddSub, AddWithCarry64, shiftVal, shift64, BitVec.shiftLeft_zero, x3, x2]
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem restorePair (base : Addr) (t : State) (h : t.spAligned = true)
    (r0 : t.mem.canRead t.sp 8 = true)
    (r1 : t.mem.canRead (t.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[15]! t =
      (((t.writeReg64 .sp (t.sp + 64)).writeReg64 .x29 (t.mem.read64 t.sp)).writeReg64 .lr
        (t.mem.read64 (t.sp + 8))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, h, r0, r1, Memory.readSized,
    State.writeReg]

def restored (base : Addr) (s t : State) : State :=
  (((t.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
    (s.readReg64 .lr)).setPC (site base 16)

def completed (base : Addr) (s t : State) (q : Input) : State :=
  (restored base s (afterHandle base s t q)).setPC (s.readReg64 .lr)

private theorem restored_sp (s : State) : frame s + 64#64 = s.sp := by
  change s.sp - 64#64 + 64#64 = s.sp
  exact BitVec.sub_add_cancel _ _

private theorem write_status (t : State) (r : Reg) (v : Addr) :
    (t.writeReg64 r v).status = t.status := by cases r <;> rfl

private theorem takeBranch {base : Addr} {s t : State} {q : Input}
    (e : Entry base s q) (pc : t.pc = resume base) (live : t.status = .Running)
    (actual : t.readReg64 .x0 = status q) (input : t.mem = allocated base s q) :
    Step base t (t.setPC (site base (if q.fits then 11 else 15))) (site base 10, []) := by
  have h : t.pc = site base 10 := pc
  apply wrapper_step 10 (input ▸ allocated_wrapper e) live h
  · change granted t instructions[10]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst (.cbz .W64 true .x0 20) t = _
    rw [Libp2p.ShellAddress.ARM64.branchNonzero, actual]
    by_cases yes : q.fits
    · simp [status, yes, State.advancePC, h, addPC]
      rfl
    · simp [status, yes, h, site, BitVec.add_assoc]
  · change (t.pc, []) = _
    rw [h]

private theorem unchanged_slot {base : Addr} {s : State} {q : Input} (e : Entry base s q)
    (fits : q.fits) (i : StackWord) :
    Agree ((allocated base s q).write64 (handleAddress s q) q.connection)
      (allocated base s q) (slot s i.val) 8 := by
  apply Agree.write64 (fun _ _ => rfl)
  intro a h outside
  exact e.stateFrame a (queue_word_span (connection_fits q fits) a outside)
    (subspan (offset := 8 * i.val) (by have := i.isLt; omega) h)


private theorem finishHandle {base : Addr} {s t : State} {q : Input}
    (e : Entry base s q) (pc : t.pc = resume base)
    (sp : t.sp = frame s) (live : t.status = .Running)
    (actual : t.readReg64 .x0 = status q) (mem : t.mem = allocated base s q) :
    Retires base ((returnTrace base s q).take (if q.fits then 5 else 1)) t
      (afterHandle base s t q) := by
  have branch := takeBranch e pc live actual mem
  by_cases fits : q.fits
  · let start := t.setPC (site base 11)
    let off := BitVec.ofNat 64 (reservation q).offset
    let offsetRead := (start.writeReg64 x2 off).setPC (site base 12)
    let argsRead := ((offsetRead.writeReg64 x3 (events s)).writeReg64 x4 q.connection).setPC (site base 13)
    let atRecord := (argsRead.writeReg64 x3 (events s + off)).setPC (site base 14)
    have before : Step base t start (site base 10, []) := by simpa only [fits, if_true] using branch
    have stable : (frame s).toNat % 16 = 0 := by
      rw [frame_nat s e.frameExtent]
      have := e.frameExtent
      have := e.stackAligned
      omega
    have reads (i : StackWord) : t.mem.canRead (slot s i.val) 8 = true := mem ▸
      allocated_read e _ _ (e.stackReadable i)
    have loaded : HasImage base t.mem := mem ▸ allocated_wrapper e
    have ro : t.mem.read64 (slot s 4) = off := mem ▸ allocated_offset e fits
    have rs : t.mem.read64 (slot s 5) = events s := mem ▸
      allocated_slot e 5 [0, 1] [6, 2, 3] rfl (by decide) (by decide)
    have rh : t.mem.read64 (slot s 6) = q.connection := mem ▸
      allocated_slot e 6 [0, 1, 5] [2, 3] rfl (by decide) (by decide)
    have w : t.mem.canWrite (handleAddress s q) 8 = true := by
      rw [mem, allocated_write base s q e]
      exact e.recordWritable fits 2
    have s11 : Step base start offsetRead (site base 11, [(slot s 4, 8, false)]) := by
      have asp : start.sp = frame s := sp
      have align := (sp_alignment start).mpr (asp ▸ stable)
      have rr : start.mem.canRead (start.sp + 32#64) 8 = true := by
        rw [asp]
        exact reads 4
      have seen : observed start instructions[11]! = (site base 11, [(slot s 4, 8, false)]) := by
        simp [observed, instructions, evalAddrMode, State.readReg64, start, State.setPC, sp, slot]
      apply wrapper_step (s := start) 11 loaded live rfl
      · change granted start instructions[11]!
        refine ⟨?_, fun _ => align⟩
        intro a n k h
        rw [seen] at h
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact reads 4
      · change (program base).evalInst instructions[11]! start = _
        rw [loadOffset base start align rr]
        have actual : start.mem.read64 (start.sp + 32) = off := by
          rw [asp]
          exact ro
        rw [actual]
        simp [offsetRead, start, State.setPC, State.advancePC, State.writeReg64, addPC]
      · exact seen
    have s12 : Step base offsetRead argsRead
        (site base 12, [(slot s 5, 8, false), (slot s 6, 8, false)]) := by
      have asp : offsetRead.sp = frame s := sp
      have align := (sp_alignment offsetRead).mpr (asp ▸ stable)
      have r5 : offsetRead.mem.canRead (offsetRead.sp + 40#64) 8 = true := by
        rw [asp]
        exact reads 5
      have r6 : offsetRead.mem.canRead (offsetRead.sp + 40#64 + 8#64) 8 = true := by
        rw [asp, BitVec.add_assoc]
        exact reads 6
      have seen : observed offsetRead instructions[12]! =
          (site base 12, [(slot s 5, 8, false), (slot s 6, 8, false)]) := by
        simp [observed, instructions, evalAddrMode, State.readReg64, asp, slot,
          offsetRead, start, sp, State.setPC, State.writeReg64, x2, BitVec.add_assoc]
      apply wrapper_step (s := offsetRead) 12 loaded live rfl
      · change granted offsetRead instructions[12]!
        refine ⟨?_, fun _ => align⟩
        intro a n k h
        rw [seen] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact reads 5
        · exact reads 6
      · change (program base).evalInst instructions[12]! offsetRead = _
        rw [loadQueueHandle base offsetRead align r5 r6]
        have a5 : offsetRead.mem.read64 (offsetRead.sp + 40) = events s := by
          rw [asp]
          exact rs
        have a6 : offsetRead.mem.read64 (offsetRead.sp + 40 + 8) = q.connection := by
          rw [asp, BitVec.add_assoc]
          exact rh
        rw [a5, a6]
        simp [argsRead, offsetRead, State.setPC, State.advancePC, State.writeReg64, x3, x4, addPC]
      · exact seen
    have s13 : Step base argsRead atRecord (site base 13, []) := by
      apply wrapper_step (s := argsRead) 13 loaded live rfl
      · change granted argsRead instructions[13]!
        exact ⟨by simp [observed, instructions], trivial⟩
      · change (program base).evalInst instructions[13]! argsRead = _
        rw [addr_assemble]
        simp [atRecord, argsRead, offsetRead, start, State.setPC, State.advancePC, State.readReg64,
          State.writeReg64, RegFile.read, RegFile.write, x3, x4, x2, addPC]
      · rfl
    have s14 : Step base atRecord (afterHandle base s t q)
        (site base 14, [(handleAddress s q, 8, true)]) := by
      have address : atRecord.readReg64 x3 + 16 = handleAddress s q := addAddress (events s) _
      have arg : atRecord.readReg64 x4 = q.connection := rfl
      have canWrite : atRecord.mem.canWrite (atRecord.readReg64 x3 + 16) 8 = true := by
        rw [address]
        exact w
      have seen : observed atRecord instructions[14]! =
          (site base 14, [(handleAddress s q, 8, true)]) := by
        change (atRecord.pc, [(atRecord.readReg64 x3 + 16, 8, true)]) = _
        rw [address]
        rfl
      apply wrapper_step (s := atRecord) 14 loaded live rfl
      · change granted atRecord instructions[14]!
        refine ⟨?_, by simp [instructions, AddrMode.baseReg, x3]⟩
        intro a n k h
        rw [seen] at h
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact w
      · change (program base).evalInst instructions[14]! atRecord = _
        rw [storeHandle base atRecord canWrite, address, arg]
        simp [afterHandle, fits, atRecord, argsRead, offsetRead, start, State.setPC, State.setMem,
          State.advancePC, State.writeReg64, RegFile.write, x3, x4, x2, addPC]
        funext i
        split <;> simp_all [off]
      · exact seen
    simp only [returnTrace, fits, if_true]
    exact .next before (.next s11 (.next s12 (.next s13 (.next s14 (.done _)))))
  · simp only [afterHandle, fits, if_false, returnTrace, List.append_nil]
    exact .next (by simpa only [fits, if_false] using branch) (.done _)

theorem finish_return {base : Addr} {s t : State} {q : Input}
    (e : Entry base s q) (pc : t.pc = resume base)
    (sp : t.sp = frame s) (live : t.status = .Running)
    (actual : t.readReg64 .x0 = status q) (mem : t.mem = allocated base s q) :
    Retires base (returnTrace base s q) t (completed base s t q) := by
  let assembled := afterHandle base s t q
  let ret := restored base s assembled
  have before := finishHandle e pc sp live actual mem
  have loaded : HasImage base assembled.mem := wrapper_loaded_after e mem
  have m : assembled.mem =
      if q.fits then (allocated base s q).write64 (handleAddress s q) q.connection
      else allocated base s q := by
    by_cases fits : q.fits <;> simp [assembled, afterHandle, fits, State.writeReg64, State.setMem,
      State.setPC, mem, x2, x3, x4]
  have atPC : assembled.pc = site base 15 := by
    by_cases fits : q.fits <;> simp [assembled, afterHandle, fits, State.setPC]
  have asp : assembled.sp = frame s := by
    by_cases fits : q.fits <;> simp [assembled, afterHandle, fits, State.setPC, State.setMem,
      State.writeReg64, x2, x3, x4, sp]
  have alive : assembled.status = .Running := by
    by_cases fits : q.fits <;> simp [assembled, afterHandle, fits, State.setPC, State.setMem,
      write_status, live]
  have align := (sp_alignment assembled).mpr (by
    rw [asp, frame_nat s e.frameExtent]
    have := e.frameExtent
    have := e.stackAligned
    omega)
  have readable (i : StackWord) : assembled.mem.canRead (slot s i.val) 8 = true := by
    rw [m]
    have original := allocated_read e _ _ (e.stackReadable i)
    by_cases fits : q.fits
    · rw [if_pos fits]
      exact write64_canRead _ _ _ _ _ original
    · simpa only [if_neg fits] using original
  have word (i : StackWord) (earlier later : List StackWord) (same : savedSlots = earlier ++ i :: later)
      (different : i ≠ 4) (unused : i ∉ later) :
      assembled.mem.read64 (slot s i.val) = saved s q i := by
    have piece := allocated_slot e i earlier later same different unused
    rw [m]
    by_cases fits : q.fits
    · rw [if_pos fits, (unchanged_slot e fits i).read64]
      exact piece
    · simpa only [if_neg fits] using piece
  have rf : assembled.mem.canRead assembled.sp 8 = true := by
    rw [asp]
    have w := readable 0
    change assembled.mem.canRead (slot s 0) 8 = true at w
    simpa only [slot0] using w
  have rr : assembled.mem.canRead (assembled.sp + 8#64) 8 = true := by
    rw [asp]
    exact readable 1
  have fpWord : assembled.mem.read64 assembled.sp = s.readReg64 .x29 := by
    rw [asp]
    have fp := word 0 [] [1, 5, 6, 2, 3] rfl (by decide) (by decide)
    change assembled.mem.read64 (slot s 0) = s.readReg64 .x29 at fp
    simpa only [slot0] using fp
  have lrWord : assembled.mem.read64 (assembled.sp + 8#64) = s.readReg64 .lr := by
    rw [asp]
    exact word 1 [0] [5, 6, 2, 3] rfl (by decide) (by decide)
  have restore : Step base assembled ret
      (site base 15, [(slot s 0, 8, false), (slot s 1, 8, false)]) := by
    have seen : observed assembled instructions[15]! =
        (site base 15, [(slot s 0, 8, false), (slot s 1, 8, false)]) := by
      simp [observed, instructions, evalAddrMode, State.readReg64, asp, atPC, slot]
    apply wrapper_step (s := assembled) 15 loaded alive atPC
    · change granted assembled instructions[15]!
      refine ⟨?_, fun _ => align⟩
      intro a n w h
      rw [seen] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact readable 0
      · exact readable 1
    · change (program base).evalInst instructions[15]! assembled = _
      rw [restorePair base assembled align rf rr, fpWord]
      have word : assembled.mem.read64 (assembled.sp + 8) = s.readReg64 .lr := lrWord
      rw [word, asp]
      change (((assembled.writeReg64 .sp (frame s + 64#64)).writeReg64 .x29
        (s.readReg64 .x29)).writeReg64 .lr (s.readReg64 .lr)).setPC (assembled.pc + 4#64) = _
      rw [restored_sp, atPC, addPC]
      rfl
    · exact seen
  have returned : Step base ret (completed base s t q) (site base 16, []) := by
    have liveRet : ret.status = .Running := by simp [ret, restored, State.setPC, write_status, alive]
    apply wrapper_step (s := ret) 16 loaded liveRet rfl
    · change granted ret instructions[16]!
      exact ⟨by simp [observed, instructions], trivial⟩
    · rfl
    · rfl
  have tailRun := Retires.next restore (Retires.next returned (Retires.done _))
  have trace : (returnTrace base s q).take (if q.fits then 5 else 1) ++
      [(site base 15, [(slot s 0, 8, false), (slot s 1, 8, false)]), (site base 16, [])] =
      returnTrace base s q := by
    by_cases fits : q.fits <;> simp [returnTrace, fits]
  rw [← trace]
  exact append before tailRun

theorem composed_memory {base : Addr} {s t : State} {q : Input} (e : Entry base s q)
    (mem : t.mem = allocated base s q) :
    (completed base s t q).mem = finalMemory s q := by
  have finish := finish_memory (s := s) (ready := ready base s q) e.queueLayout
    (ready_state base s q) (ready_offset base s q) (spent_full s q)
  by_cases fits : q.fits <;>
    simpa [completed, restored, afterHandle, fits, State.setPC, State.setMem, State.writeReg64,
      allocated, handleAddress, mem, x2, x3, x4] using finish

end Libp2p.QClose.ARM64
