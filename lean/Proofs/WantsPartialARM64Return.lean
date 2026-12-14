import Proofs.WantsPartialARM64Topic

namespace Libp2p.WantsPartial.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (ambient read64_after_write64 write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

private theorem topicSlot {s : State} {address : Addr} (h : Span (slot s 6) 8 address) :
    Span (frame s) 64 address :=
  subspan (offset := 48) (size := 8) (by decide) h

theorem topicMem_agree (s : State) {a : Addr} {n : Nat}
    (apart : Disjoint a n (frame s) 64) : Agree (topicMemory s) s.mem a n := by
  unfold topicMemory
  exact (Agree.write64 (fun _ _ => rfl) (fun p left right => apart p left (topicSlot right))).trans
    (flagsMemory_agree s apart)

theorem topicMem_saved (s : State) (i : StackWord) (notTopic : i ≠ 6) :
    (topicMemory s).read64 (slot s i.val) = (flagsMemory s).read64 (slot s i.val) := by
  unfold topicMemory
  have same : Agree (flagsMemory s) (flagsMemory s) (slot s i.val) 8 := fun _ _ => rfl
  exact (same.write64 (value := topicOffsetValue s) (slots_disjoint s i 6 notTopic)).read64

theorem topicMem_offset (s : State) :
    (topicMemory s).read64 (slot s 6) = topicOffsetValue s :=
  read64_after_write64 _ _ _

theorem flagsMem_result (s : State) :
    (flagsMemory s).read64 (slot s 5) = (flagsInput s).result :=
  read64_after_write64 _ _ _

theorem topicMem_flags {base : Addr} {s : State} (e : Entry base s) :
    (topicMemory s).read64 (topicAddress s) = (input s).topicFlags := by
  exact ((topicMem_agree s e.stateFrame).subspan
    (offset := TopicAt.slotOffset (input s).topicTable.toNat (input s).topic.toNat + topicFlagsOffset)
    (size := 8) (flagsWithinTopic e.layout)).read64

theorem topicMem_read (s : State) (a : Addr) (n : Nat)
    (grant : s.mem.canRead a n = true) : (topicMemory s).canRead a n = true := by
  unfold topicMemory
  exact write64_canRead _ _ _ _ _ (flagsMemory_canRead s _ _ grant)

private theorem spill_grants (m : Memory) (p v a : Addr) (n : Nat) :
    (m.write64 p v).canWrite a n = m.canWrite a n := by
  simp only [Memory.write64, Memory.canWrite, write8_allPerm]

theorem topicMem_write (s : State) (a : Addr) (n : Nat) :
    (topicMemory s).canWrite a n = s.mem.canWrite a n :=
  (spill_grants _ _ _ _ _).trans (flagsMemory_canWrite s a n)

theorem topicMem_image {base : Addr} {s : State} (e : Entry base s) :
    HasImage base (topicMemory s) := by
  intro i
  obtain ⟨aligned, perm, word⟩ := e.image i
  have apart : Disjoint base 84 (frame s) 64 := fun a c m => e.frameImage a m c
  have same := (topicMem_agree s apart).subspan (offset := 4 * i.val) (size := 4)
    (by have := i.isLt; omega)
  exact ⟨aligned, same.canExec.trans perm, same.read32.trans word⟩

theorem finalMem_image {base : Addr} {s : State} (e : Entry base s) :
    HasImage base (finalMemory s) := by
  intro i
  obtain ⟨aligned, perm, word⟩ := topicMem_image e i
  have apart : Disjoint base 84 (outputAddr s) 8 := fun a c m => e.outputImage a m c
  have same : Agree (finalMemory s) (topicMemory s) base 84 :=
    Agree.write64 (value := (input s).outcome) (fun _ _ => rfl) apart
  have segment := same.subspan (offset := 4 * i.val) (size := 4)
    (by have := i.isLt; omega)
  exact ⟨aligned, segment.canExec.trans perm, segment.read32.trans word⟩

theorem actual_bit_address (s : State) :
    stateAddr s + topicOffsetValue s + 8#64 = topicAddress s := by
  unfold topicOffsetValue
  rw [← TopicAt.scalarOffset]
  exact (flagsAddress (input s)).symm

private theorem read_stack (base : Addr) (t : State) (a : Reg) (off : Addr)
    (aligned : t.spAligned = true) (grant : t.mem.canRead (t.sp + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false a (.Offset .sp off)) t =
      (t.writeReg64 a (t.mem.read64 (t.sp + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.readReg64, aligned, grant,
    Memory.readSized, State.writeReg]

private theorem read_stack_pair (base : Addr) (t : State) (a b : Reg) (off : Addr)
    (aligned : t.spAligned = true) (first : t.mem.canRead (t.sp + off) 8 = true)
    (second : t.mem.canRead (t.sp + off + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) t =
      ((t.writeReg64 a (t.mem.read64 (t.sp + off))).writeReg64 b
        (t.mem.read64 (t.sp + off + 8#64))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, first, second,
    Memory.readSized, State.writeReg]

private theorem read_saved (s : State) (i : StackWord) (notFlag : i ≠ 5) (notTopic : i ≠ 6)
    (before after : List StackWord) (written : savedSlots = before ++ i :: after)
    (last : i ∉ after) : (topicMemory s).read64 (slot s i.val) = saved s i :=
  (topicMem_saved s i notTopic).trans (flagsMemory_word s i notFlag before after written last)

private theorem addPC (base : Addr) (i : Nat) : site base i + 4#64 = site base (i + 1) := by
  unfold site
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem frameAligned {base : Addr} {s : State} (e : Entry base s) :
    (frame s).toNat % 16 = 0 := by
  rw [frame_nat s e.stackExtent]
  have := e.stackAligned
  have := e.stackExtent
  omega

def loadedState (base : Addr) (s t : State) : State :=
  (t.writeReg64 x3 (stateAddr s)).setPC (site base 11)

def loadedArgs (base : Addr) (s t : State) : State :=
  (((loadedState base s t).writeReg64 x4 (flagsInput s).result).writeReg64 x5
    (topicOffsetValue s)).setPC (site base 12)

def recordReady (base : Addr) (s t : State) : State :=
  ((loadedArgs base s t).writeReg64 x3 (stateAddr s + topicOffsetValue s)).setPC (site base 13)

def loadedWord (base : Addr) (s t : State) : State :=
  ((recordReady base s t).writeReg64 x3 (input s).topicFlags).setPC (site base 14)

def extracted (base : Addr) (s t : State) : State :=
  ((loadedWord base s t).writeReg64 x3 (((input s).topicFlags >>> (3 : Nat)) &&& 1#64))
    |>.setPC (site base 15)

def combined (base : Addr) (s t : State) : State :=
  ((extracted base s t).writeReg64 x3 (input s).outcome).setPC (site base 16)

def outputReady (base : Addr) (s t : State) : State :=
  ((combined base s t).writeReg64 x2 (outputAddr s)).setPC (site base 17)

def stored (base : Addr) (s t : State) : State :=
  ((outputReady base s t).setMem (finalMemory s)).setPC (site base 18)

def zeroed (base : Addr) (s t : State) : State :=
  ((stored base s t).writeReg64 .x0 0).setPC (site base 19)

def restored (base : Addr) (s t : State) : State :=
  ((((zeroed base s t).writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr
    (s.readReg64 .lr)).setPC (site base 20)

def finished (base : Addr) (s t : State) : State :=
  (restored base s t).setPC (s.readReg64 .lr)

private theorem loadStateStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) : Step base t (loadedState base s t) (wrapperAccess base s 10) := by
  obtain ⟨pc, sp, run, mem, _, _⟩ := r
  have grant : t.mem.canRead (t.sp + 16#64) 8 = true := by
    rw [mem, sp]
    exact topicMem_read s _ _ (e.stackReadable 2)
  have aligned := (sp_alignment t).mpr (sp ▸ frameAligned e)
  have saved : t.mem.read64 (t.sp + 16#64) = stateAddr s := by
    rw [mem, sp]
    exact read_saved s 2 (by decide) (by decide) [0, 1] [3, 4] rfl (by decide)
  have hpc : t.pc = site base 10 := pc
  apply wrapper_step 10 (mem ▸ topicMem_image e) (run.trans e.running) hpc
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(t.sp + 16#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset .sp 16#64)) t = _
    rw [read_stack base t x3 16#64 aligned grant, saved]
    change (t.writeReg64 x3 (stateAddr s)).setPC (t.pc + 4#64) = _
    rw [hpc, addPC]
    rfl
  · change (t.pc, [(t.sp + 16#64, 8, false)]) = _
    rw [hpc, sp]
    rfl

private theorem loadArgsStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (loadedState base s t) (loadedArgs base s t) (wrapperAccess base s 11) := by
  obtain ⟨_, sp, run, mem, _, _⟩ := r
  let u := loadedState base s t
  have sameMem : u.mem = topicMemory s := mem
  have sameSP : u.sp = frame s := sp
  have h0 : u.mem.canRead (u.sp + 40#64) 8 = true := by
    rw [sameMem, sameSP]
    exact topicMem_read s _ _ (e.stackReadable 5)
  have h1 : u.mem.canRead (u.sp + 40#64 + 8#64) 8 = true := by
    rw [sameMem, sameSP, BitVec.add_assoc]
    exact topicMem_read s _ _ (e.stackReadable 6)
  have aligned := (sp_alignment u).mpr (sameSP ▸ frameAligned e)
  have v0 : u.mem.read64 (u.sp + 40#64) = (flagsInput s).result := by
    rw [sameMem, sameSP]
    exact (topicMem_saved s 5 (by decide)).trans (flagsMem_result s)
  have v1 : u.mem.read64 (u.sp + 40#64 + 8#64) = topicOffsetValue s := by
    rw [sameMem, sameSP, BitVec.add_assoc]
    exact topicMem_offset s
  apply wrapper_step (s := u) 11 (sameMem ▸ topicMem_image e) (run.trans e.running) (by rfl)
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(u.sp + 40#64, 8, false), (u.sp + 40#64 + 8#64, 8, false)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  · change (program base).evalInst (.ldp .W64 false x4 x5 (.Offset .sp 40#64)) u = _
    rw [read_stack_pair base u x4 x5 40#64 aligned h0 h1, v0, v1]
    change ((u.writeReg64 x4 (flagsInput s).result).writeReg64 x5 (topicOffsetValue s)).setPC (site base 11 + 4#64) = _
    rw [addPC]
    rfl
  · change (site base 11, [(u.sp + 40#64, 8, false), (u.sp + 40#64 + 8#64, 8, false)]) = _
    rw [sameSP, BitVec.add_assoc]
    rfl

private theorem recordStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (loadedArgs base s t) (recordReady base s t) (wrapperAccess base s 12) := by
  obtain ⟨_, _, run, mem, _, _⟩ := r
  let u := loadedArgs base s t
  have sameMem : u.mem = topicMemory s := mem
  apply wrapper_step (s := u) 12 (sameMem ▸ topicMem_image e) (run.trans e.running) (by rfl)
  · refine ⟨?_, trivial⟩
    intro a n w h
    change (a, n, w) ∈ [] at h
    cases h
  · change (program base).evalInst (.addSubShift .W64 .ADD x3 x3 x5 .LSL 0) u = _
    have eval : (program base).evalInst (.addSubShift .W64 .ADD x3 x3 x5 .LSL 0) u =
        (u.writeReg64 x3 (u.readReg64 x3 + u.readReg64 x5)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execAddSubShift, State.readReg,
        State.writeReg, evalAddSub, AddWithCarry64, shiftVal, shift64, BitVec.shiftLeft_zero, x3, x5]
      rw [BitVec.setWidth_add _ _ (by decide)]
      simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
    rw [eval]
    change (u.writeReg64 x3 (stateAddr s + topicOffsetValue s)).setPC (site base 12 + 4#64) = _
    rw [addPC]
    rfl
  · rfl

private theorem wordStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (recordReady base s t) (loadedWord base s t) (wrapperAccess base s 13) := by
  obtain ⟨_, _, run, mem, _, _⟩ := r
  let u := recordReady base s t
  have sameMem : u.mem = topicMemory s := mem
  have addr : u.readReg64 x3 + 8#64 = topicAddress s := actual_bit_address s
  have grant : u.mem.canRead (u.readReg64 x3 + 8#64) 8 = true := by
    rw [sameMem, addr]
    exact topicMem_read s _ _ (e.stateReadable _ 8 (flagsWithinTopic e.layout))
  apply wrapper_step (s := u) 13 (sameMem ▸ topicMem_image e) (run.trans e.running) (by rfl)
  · refine ⟨?_, fun h => by cases h⟩
    intro a n w member
    change (a, n, w) ∈ [(u.readReg64 x3 + 8#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset x3 8#64)) u = _
    have eval : (program base).evalInst (.ldr .W64 .X64 false x3 (.Offset x3 8#64)) u =
        (u.writeReg64 x3 (u.mem.read64 (u.readReg64 x3 + 8#64))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, x3] at *
    rw [eval, addr, sameMem, topicMem_flags e]
    change (u.writeReg64 x3 (input s).topicFlags).setPC (site base 13 + 4#64) = _
    rw [addPC]
    rfl
  · change (site base 13, [(u.readReg64 x3 + 8#64, 8, false)]) = _
    rw [addr]
    rfl

private theorem extractStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (loadedWord base s t) (extracted base s t) (wrapperAccess base s 14) := by
  obtain ⟨_, _, run, mem, _, _⟩ := r
  let u := loadedWord base s t
  have sameMem : u.mem = topicMemory s := mem
  apply wrapper_step (s := u) 14 (sameMem ▸ topicMem_image e) (run.trans e.running) (by rfl)
  · refine ⟨?_, trivial⟩
    intro a n w h
    change (a, n, w) ∈ [] at h
    cases h
  · change (program base).evalInst (.bitfield .W64 .UBFM x3 x3 3 3) u = _
    unfold Program.evalInst execInstWithSvc execBitfield
    change (u.writeReg64 x3 (evalBitfield .W64 .UBFM (u.readReg64 x3) (u.readReg64 x3) 3 3)).advancePC = _
    have effect (value : Addr) : evalBitfield .W64 .UBFM value value 3 3 =
        (value >>> (3 : Nat)) &&& 1#64 := rfl
    rw [effect]
    change (u.writeReg64 x3 (((input s).topicFlags >>> (3 : Nat)) &&& 1#64)).setPC (site base 14 + 4#64) = _
    rw [addPC]
    rfl
  · rfl

private theorem combineStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (extracted base s t) (combined base s t) (wrapperAccess base s 15) := by
  obtain ⟨_, _, run, mem, _, _⟩ := r
  let u := extracted base s t
  have sameMem : u.mem = topicMemory s := mem
  apply wrapper_step (s := u) 15 (sameMem ▸ topicMem_image e) (run.trans e.running) (by rfl)
  · refine ⟨?_, trivial⟩
    intro a n w h
    change (a, n, w) ∈ [] at h
    cases h
  · change (program base).evalInst (.logicalShift .W64 .AND x3 x3 x4 .LSL 0) u = _
    change (u.writeReg64 x3 ((((input s).topicFlags >>> (3 : Nat)) &&& 1#64) &&&
      (((flagsInput s).result) <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero]
    have h := resultFromCallees (input s).enabled (input s).capability
      (input s).subscription (input s).topicFlags
    change ((flagsInput s).result &&& ((input s).topicFlags >>> (3 : Nat))) &&&
      1#64 = (input s).outcome at h
    rw [BitVec.and_comm (_ &&& 1#64), ← BitVec.and_assoc, h]
    change (u.writeReg64 x3 (input s).outcome).setPC (site base 15 + 4#64) = _
    rw [addPC]
    rfl
  · rfl

private theorem outputStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (combined base s t) (outputReady base s t) (wrapperAccess base s 16) := by
  obtain ⟨_, sp, run, mem, _, _⟩ := r
  let u := combined base s t
  have sameMem : u.mem = topicMemory s := mem
  have sameSP : u.sp = frame s := sp
  have grant : u.mem.canRead (u.sp + 32#64) 8 = true := by
    rw [sameMem, sameSP]
    exact topicMem_read s _ _ (e.stackReadable 4)
  have aligned := (sp_alignment u).mpr (sameSP ▸ frameAligned e)
  have value : u.mem.read64 (u.sp + 32#64) = outputAddr s := by
    rw [sameMem, sameSP]
    exact read_saved s 4 (by decide) (by decide) [0, 1, 2, 3] [] rfl (by decide)
  apply wrapper_step (s := u) 16 (sameMem ▸ topicMem_image e) (run.trans e.running) (by rfl)
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(u.sp + 32#64, 8, false)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.ldr .W64 .X64 false x2 (.Offset .sp 32#64)) u = _
    rw [read_stack base u x2 32#64 aligned grant, value]
    change (u.writeReg64 x2 (outputAddr s)).setPC (site base 16 + 4#64) = _
    rw [addPC]
    rfl
  · change (site base 16, [(u.sp + 32#64, 8, false)]) = _
    rw [sameSP]
    rfl

private theorem storeStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (outputReady base s t) (stored base s t) (wrapperAccess base s 17) := by
  obtain ⟨_, _, run, mem, _, _⟩ := r
  let u := outputReady base s t
  have sameMem : u.mem = topicMemory s := mem
  have grant : u.mem.canWrite (outputAddr s) 8 = true :=
    sameMem ▸ (topicMem_write s _ _).trans e.outputWritable
  apply wrapper_step (s := u) 17 (sameMem ▸ topicMem_image e) (run.trans e.running) (by rfl)
  · refine ⟨?_, fun h => by cases h⟩
    intro a n w member
    change (a, n, w) ∈ [(outputAddr s + 0#64, 8, true)] at member
    simp only [List.mem_singleton, Prod.mk.injEq, BitVec.add_zero] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    exact grant
  · change (program base).evalInst (.str .X64 x3 (.Offset x2 0#64)) u = _
    have actual : u.mem.canWrite (u.readReg64 (.gpr 2#5)) 8 = true := grant
    have eval : (program base).evalInst (.str .X64 x3 (.Offset x2 0#64)) u =
        (u.setMem (u.mem.write64 (outputAddr s) (input s).outcome)).advancePC := by
      simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, x2, Bool.true_eq, BitVec.add_zero,
        actual, Bool.not_true, if_false, Memory.writeSized]
      change (if false = true then _ else if (!u.mem.canWrite (outputAddr s) 8) = true then _
        else (u.setMem (u.mem.write64 (outputAddr s) (input s).outcome)).advancePC) = _
      simp [grant]
    rw [eval, sameMem]
    change (u.setMem (finalMemory s)).setPC (site base 17 + 4#64) = _
    rw [addPC]
    rfl
  · change (site base 17, [(outputAddr s + 0#64, 8, true)]) = _
    rw [BitVec.add_zero]
    rfl

private theorem zeroStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (stored base s t) (zeroed base s t) (wrapperAccess base s 18) := by
  obtain ⟨_, _, run, _, _, _⟩ := r
  apply wrapper_step (s := stored base s t) 18 (finalMem_image e) (run.trans e.running) (by rfl)
  · refine ⟨?_, trivial⟩
    intro a n w h
    change (a, n, w) ∈ [] at h
    cases h
  · change ((stored base s t).writeReg64 .x0 0).setPC (site base 18 + 4#64) = _
    rw [addPC]
    rfl
  · rfl

private theorem restoreStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (zeroed base s t) (restored base s t) (wrapperAccess base s 19) := by
  obtain ⟨_, sp, run, _, _, _⟩ := r
  let u := zeroed base s t
  have sameSP : u.sp = frame s := sp
  have readSlot (i : StackWord) : u.mem.canRead (slot s i.val) 8 = true :=
    write64_canRead _ _ _ _ _ (topicMem_read s _ _ (e.stackReadable i))
  have r0 : u.mem.canRead u.sp 8 = true := by
    rw [sameSP]
    have h := readSlot 0
    change u.mem.canRead (frame s + 0#64) 8 = true at h
    simpa only [BitVec.add_zero] using h
  have r1 : u.mem.canRead (u.sp + 8#64) 8 = true := sameSP ▸ readSlot 1
  have aligned := (sp_alignment u).mpr (sameSP ▸ frameAligned e)
  have value (i : StackWord) : u.mem.read64 (slot s i.val) =
      (topicMemory s).read64 (slot s i.val) := by
    have sep : Disjoint (slot s i.val) 8 (outputAddr s) 8 := fun a l r =>
      e.outputFrame a r (subspan (offset := 8 * i.val) (by have := i.isLt; omega) l)
    exact (Agree.write64 (value := (input s).outcome) (fun _ _ => rfl) sep).read64
  have v0 : u.mem.read64 u.sp = s.readReg64 .x29 := by
    rw [sameSP]
    have h := (value 0).trans (read_saved s 0 (by decide) (by decide) [] [1, 2, 3, 4] rfl (by decide))
    change u.mem.read64 (frame s + 0#64) = _ at h
    simpa only [BitVec.add_zero] using h
  have v1 : u.mem.read64 (u.sp + 8#64) = s.readReg64 .lr := by
    rw [sameSP]
    exact (value 1).trans (read_saved s 1 (by decide) (by decide) [0] [2, 3, 4] rfl (by decide))
  apply wrapper_step (s := u) 19 (finalMem_image e) (run.trans e.running) (by rfl)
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
        checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized, State.writeReg]
    rw [eval, v0, v1, sameSP]
    have giveBack : frame s + 64#64 = s.sp := BitVec.sub_add_cancel _ _
    rw [giveBack]
    change (((u.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64 .lr (s.readReg64 .lr)).setPC (site base 19 + 4#64) = _
    rw [addPC]
    rfl
  · change (site base 19, [(u.sp, 8, false), (u.sp + 8#64, 8, false)]) = _
    rw [sameSP]
    change (_, [(frame s, 8, false), (frame s + 8#64, 8, false)]) =
      (_, [(frame s + 0#64, 8, false), (frame s + 8#64, 8, false)])
    rw [BitVec.add_zero]

private theorem finishStep {base : Addr} {s t : State} (e : Entry base s)
    (r : TopicReturned base s t) :
    Step base (restored base s t) (finished base s t) (wrapperAccess base s 20) := by
  obtain ⟨_, _, run, _, _, _⟩ := r
  apply wrapper_step (s := restored base s t) 20 (finalMem_image e) (run.trans e.running) (by rfl)
  · refine ⟨?_, trivial⟩
    intro a n w h
    change (a, n, w) ∈ [] at h
    cases h
  · rfl
  · rfl

theorem suffix_retire {base : Addr} {s t : State} (e : Entry base s) (r : TopicReturned base s t) :
    Retires base ((List.range 11).map (fun i => wrapperAccess base s (i + 10))) t
      (finished base s t) :=
  .next (loadStateStep e r) (.next (loadArgsStep e r) (.next (recordStep e r)
    (.next (wordStep e r) (.next (extractStep e r) (.next (combineStep e r)
    (.next (outputStep e r) (.next (storeStep e r) (.next (zeroStep e r)
    (.next (restoreStep e r) (.next (finishStep e r) (.done _)))))))))))

end Libp2p.WantsPartial.ARM64
