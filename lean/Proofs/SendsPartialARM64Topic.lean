import Proofs.SendsPartialARM64Flags

namespace Libp2p.SendsPartial.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (ambient write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def TopicReturned (base : Addr) (s t : State) : Prop :=
  t.pc = topicResume base ∧ t.sp = frame s ∧ t.status = s.status ∧
  t.mem = (flagsMemory s).write64 (slot s 6)
      (BitVec.ofNat 64 (TopicAt.slotOffset (input s).topicTable.toNat (input s).topic.toNat)) ∧
  t.trace = s.trace ∧ ambient t = ambient (s.writeReg64 .sp (frame s))

structure FlagsReturned (base : Addr) (s t : State) : Prop where
  pc : t.pc = flagsResume base
  sp : t.sp = frame s
  running : t.status = s.status
  memory : t.mem = flagsMemory s

theorem flagsMemory_agree (s : State) {a : Addr} {n : Nat}
    (apart : Disjoint a n (frame s) 64) : Agree (flagsMemory s) s.mem a n := by
  unfold flagsMemory
  rw [← spent_full]
  refine (Agree.write64 (fun _ _ => rfl) ?_).trans (spent_agree s 5 apart)
  intro p range touched
  exact apart p range (subspan (offset := 40) (size := 8) (by decide) touched)

theorem flagsMemory_canRead (s : State) (a : Addr) (n : Nat)
    (grant : s.mem.canRead a n = true) : (flagsMemory s).canRead a n = true := by
  unfold flagsMemory
  rw [← spent_full]
  exact write64_canRead _ _ _ _ _ (spent_canRead s 5 a n grant)

theorem flagsMemory_canWrite (s : State) (a : Addr) (n : Nat) :
    (flagsMemory s).canWrite a n = s.mem.canWrite a n := by
  unfold flagsMemory
  rw [← spent_full]
  exact (by simp only [Memory.write64, Memory.canWrite, write8_allPerm] :
    ((spent s 5).write64 (slot s 5) (flagsInput s).result).canWrite a n =
      (spent s 5).canWrite a n).trans (spent_canWrite s 5 a n)

theorem flagsMemory_word (s : State) (i : StackWord) (notOut : i ≠ 5)
    (before after : List StackWord) (written : savedSlots = before ++ i :: after)
    (last : i ∉ after) : (flagsMemory s).read64 (slot s i.val) = saved s i := by
  unfold flagsMemory
  rw [← spent_full]
  have same : Agree (spent s 5) (spent s 5) (slot s i.val) 8 := fun _ _ => rfl
  exact (same.write64 (value := (flagsInput s).result) (slots_disjoint s i 5 notOut)).read64.trans
    (saved_word s before after i written last)

theorem flagsMemory_code {base : Addr} {s : State} (e : Entry base s) :
    HasImage base (flagsMemory s) := by
  intro i
  obtain ⟨aligned, perm, word⟩ := e.image i
  have apart : Disjoint base 84 (frame s) 64 := fun a c m => e.frameImage a m c
  have same := (flagsMemory_agree s apart).subspan (offset := 4 * i.val) (size := 4)
    (by have h : i.val < 21 := i.isLt; omega)
  exact ⟨aligned, same.canExec.trans perm, same.read32.trans word⟩

private theorem frameAligned {base : Addr} {s : State} (e : Entry base s) :
    (frame s).toNat % 16 = 0 := by
  rw [frame_nat s e.stackExtent]
  have := e.stackAligned
  have := e.stackExtent
  omega

def between (base : Addr) (s t : State) (i : Nat) : State :=
  if i = 0 then t else
  let u := t.writeReg64 .x0 (stateAddr s)
  let u := u.writeReg64 x1 (if 2 ≤ i then topicIndexAddr s else queryAddr s)
  let u := if 3 ≤ i then u.writeReg64 x2 (slot s 6) else u
  let u := if 4 ≤ i then u.writeReg64 .lr (topicResume base) else u
  u.setPC (if 4 ≤ i then topicEntry base else site base (6 + i))

def topicReady (base : Addr) (s t : State) : State := between base s t 4

private theorem between_memory (base : Addr) (s t : State) (i : Nat) :
    (between base s t i).mem = t.mem := by
  unfold between
  repeat' first | split | rfl

private theorem between_sp (base : Addr) (s t : State) (i : Nat) :
    (between base s t i).sp = t.sp := by
  unfold between
  repeat' first | split | rfl

private theorem between_run (base : Addr) (s t : State) (i : Nat) :
    (between base s t i).status = t.status := by
  unfold between
  repeat' first | split | rfl

private theorem load_pair (base : Addr) (t : State) (offset : Addr) (a b : Reg)
    (aligned : t.spAligned = true)
    (r0 : t.mem.canRead (t.sp + offset) 8 = true)
    (r1 : t.mem.canRead (t.sp + offset + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset .sp offset)) t =
      (((t.writeReg64 a (t.mem.read64 (t.sp + offset))).writeReg64 b
        (t.mem.read64 (t.sp + offset + 8#64))).advancePC) := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    checkRegSPAligned, AddrMode.baseReg, aligned, State.readReg64, r0, r1, Memory.readSized, State.writeReg]

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write

private theorem between0 {base : Addr} {s t : State} (e : Entry base s) (callee : FlagsReturned base s t) :
    Step base t (between base s t 1) (wrapperAccess base s 6) := by
  have loaded : HasImage base t.mem := callee.memory ▸ flagsMemory_code e
  have live := callee.running.trans e.running
  have aligned : t.spAligned = true := (sp_alignment t).mpr (callee.sp ▸ frameAligned e)
  have r0 : t.mem.canRead (t.sp + 16#64) 8 = true := by
    rw [callee.memory, callee.sp]
    exact flagsMemory_canRead s _ _ (e.stackReadable 2)
  have r1 : t.mem.canRead (t.sp + 16#64 + 8#64) 8 = true := by
    rw [callee.memory, callee.sp, BitVec.add_assoc]
    exact flagsMemory_canRead s _ _ (e.stackReadable 3)
  have pc : t.pc = site base 6 := callee.pc
  apply wrapper_step 6 loaded live pc
  · change granted t instructions[6]!
    refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(t.sp + 16#64, 8, false), (t.sp + 16#64 + 8#64, 8, false)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  · change (program base).evalInst (.ldp .W64 false .x0 x1 (.Offset .sp 16#64)) t = _
    rw [load_pair base t 16#64 .x0 x1 aligned r0 r1, callee.sp, callee.memory, BitVec.add_assoc]
    have next : t.pc + 4#64 = site base 7 := by rw [pc]; simp [site, BitVec.add_assoc]
    change (t.writeReg64 .x0 ((flagsMemory s).read64 (frame s + 16#64)) |>.writeReg64 x1 ((flagsMemory s).read64 (frame s + 24#64)) |>.setPC (t.pc + 4#64)) = _
    rw [next]
    have r2 : (flagsMemory s).read64 (frame s + 16#64) = stateAddr s :=
      flagsMemory_word s 2 (by decide) [0, 1] [3, 4] rfl (by decide)
    have r3 : (flagsMemory s).read64 (frame s + 24#64) = queryAddr s :=
      flagsMemory_word s 3 (by decide) [0, 1, 2] [4] rfl (by decide)
    simp [between, r2, r3, site, BitVec.add_assoc]
  · change (t.pc, [(t.sp + 16#64, 8, false), (t.sp + 16#64 + 8#64, 8, false)]) = _
    rw [pc, callee.sp, BitVec.add_assoc]
    rfl

private theorem between1 {base : Addr} {s t : State} (e : Entry base s) (callee : FlagsReturned base s t) :
    Step base (between base s t 1) (between base s t 2) (wrapperAccess base s 7) := by
  let u := between base s t 1
  have loaded : HasImage base u.mem := callee.memory ▸ flagsMemory_code e
  have live := callee.running.trans e.running
  apply wrapper_step 7 loaded live (by rfl)
  · change granted u instructions[7]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[7]! u = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, u, between, slot, site, BitVec.add_assoc, x1,
      topicIndexAddr]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
    all_goals funext i; by_cases h : i = (1#5); (repeat first | rw [if_pos h] | rw [if_neg h])
  · rfl

private theorem between2 {base : Addr} {s t : State} (e : Entry base s) (callee : FlagsReturned base s t) :
    Step base (between base s t 2) (between base s t 3) (wrapperAccess base s 8) := by
  let u := between base s t 2
  have loaded : HasImage base u.mem := callee.memory ▸ flagsMemory_code e
  have live := callee.running.trans e.running
  apply wrapper_step 8 loaded live (by rfl)
  · change granted u instructions[8]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[8]! u = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, u, between, slot, site, BitVec.add_assoc, x2, callee.sp]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
    all_goals funext i; by_cases h : i = (1#5); (repeat first | rw [if_pos h] | rw [if_neg h])
  · rfl

private theorem between3 {base : Addr} {s t : State} (e : Entry base s) (callee : FlagsReturned base s t) :
    Step base (between base s t 3) (topicReady base s t) (wrapperAccess base s 9) := by
  let u := between base s t 3
  have loaded : HasImage base u.mem := callee.memory ▸ flagsMemory_code e
  have live := callee.running.trans e.running
  apply wrapper_step 9 loaded live (by rfl)
  · change granted u instructions[9]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst (.bl (-21972)) u = _
    have h := topic_target base
    simp [Program.evalInst, execInstWithSvc, u, topicReady, between, topicResume, site] at h ⊢
    simpa [BitVec.add_assoc] using h
  · rfl

theorem between_retire {base : Addr} {s t : State} (e : Entry base s) (callee : FlagsReturned base s t) :
    Retires base ([6, 7, 8, 9].map (wrapperAccess base s)) t (topicReady base s t) :=
  .next (between0 e callee) (.next (between1 e callee) (.next (between2 e callee)
    (.next (between3 e callee) (.done _))))

private theorem topic_resume_apart (base : Addr) (i : Fin 7) :
    topicResume base ≠ topicEntry base + BitVec.ofNat 64 (4 * i.val) := by
  intro eq
  change base + 40#64 = base - 21936#64 + BitVec.ofNat 64 (4 * i.val) at eq
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at eq
  have cancel := (BitVec.add_right_inj base).mp eq
  have moved := congrArg (fun a => 21936#64 + a) cancel
  change 21936#64 + 40#64 = 21936#64 + (-21936#64 + BitVec.ofNat 64 (4 * i.val)) at moved
  rw [← BitVec.add_assoc, show (21936#64 : Addr) + (-21936#64) = 0#64 from rfl,
    BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  change 21960 = (BitVec.ofNat 64 (4 * i.val)).toNat at n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)] at n
  have := i.isLt
  omega

set_option maxHeartbeats 240000 in
private theorem topicBoundary {base : Addr} {s t : State} (e : Entry base s)
    (callee : FlagsReturned base s t) :
    TopicAt.ARM64.Entry (topicEntry base) (topicReady base s t) := by
  let u := topicReady base s t
  have mem : u.mem = flagsMemory s := callee.memory
  have x0eq : u.readReg64 .x0 = stateAddr s := rfl
  have x1eq : u.readReg64 x1 = topicIndexAddr s := rfl
  have x2eq : u.readReg64 x2 = slot s 6 := rfl
  have sameState := flagsMemory_agree s e.stateFrame
  have sameQuery := flagsMemory_agree s e.queryFrame
  have header : 2008 ≤ (input s).bytes := e.layout.topicHeader
  have bound (n : Nat) (h : n + 8 ≤ 2008) : n + 8 ≤ (input s).bytes := Nat.le_trans h header
  have size : TopicAt.ARM64.stateSize u = (input s).bytes := by
    unfold TopicAt.ARM64.stateSize
    rw [x0eq, mem]
    have h := (sameState.subspan (offset := 0) (size := 8) (bound 0 (by decide))).read64
    change (flagsMemory s).read64 (stateAddr s + 0#64) = s.mem.read64 (stateAddr s + 0#64) at h
    rw [BitVec.add_zero] at h
    exact congrArg BitVec.toNat h
  have ts : TopicAt.ARM64.tableStart u = (input s).topicTable := by
    unfold TopicAt.ARM64.tableStart TopicAt.ARM64.tableField
    rw [x0eq, mem]
    exact (sameState.subspan (offset := TopicAt.topicOffsetField) (size := 8)
      (bound _ (by decide))).read64
  have tc : TopicAt.ARM64.tableCount u = (input s).topicCount.toNat := by
    unfold TopicAt.ARM64.tableCount TopicAt.ARM64.tableField
    rw [x0eq, mem, BitVec.add_assoc]
    exact congrArg BitVec.toNat ((sameState.subspan (offset := 1352) (size := 8)
      (bound 1352 (by decide))).read64)
  have ti : TopicAt.ARM64.indexValue u = (input s).topic := by
    unfold TopicAt.ARM64.indexValue
    rw [x1eq, mem]
    exact (sameQuery.subspan (offset := 8) (size := 8) (by decide)).read64
  have indexNat : (topicIndexAddr s).toNat = (queryAddr s).toNat + 8 := by
    have h := e.layout.partialFlags.querySpan
    unfold topicIndexAddr
    rw [BitVec.toNat_add]
    change ((queryAddr s).toNat + 8) % 2^64 = _
    exact Nat.mod_eq_of_lt (by change (queryAddr s).toNat + 16 ≤ 2^64 at h; omega)
  constructor
  · rw [mem]
    intro i
    obtain ⟨aligned, executable, word⟩ := e.topicImage i
    have apart : Disjoint (topicEntry base) 28 (frame s) 64 := fun a c m => e.frameTopic a m c
    have same := (flagsMemory_agree s apart).subspan (offset := 4 * i.val) (size := 4)
      (by have h : i.val < 7 := i.isLt; omega)
    exact ⟨aligned, same.canExec.trans executable, same.read32.trans word⟩
  · exact callee.running.trans e.running
  · rfl
  · rw [size, ts, tc]
    exact e.layout.topics
  · rw [ti, tc]
    exact e.layout.topicIndex
  · rw [size, x0eq]
    exact e.layout.partialFlags.stateSpan
  · rw [size, x0eq, mem]
    intro i h
    exact flagsMemory_canRead s _ _ (e.stateReadable i 1 (by omega))
  · rw [x1eq, indexNat]
    have := e.layout.partialFlags.querySpan
    exact by change (queryAddr s).toNat + 16 ≤ 2^64 at this; omega
  · rw [x2eq]
    exact slotExtent e 6
  · unfold TopicAt.ARM64.tableField
    rw [x0eq, mem]
    exact flagsMemory_canRead s _ _ (e.stateReadable TopicAt.topicOffsetField 8
      (bound _ (by decide)))
  · rw [x1eq, mem]
    exact flagsMemory_canRead s _ _ (e.queryReadable 8 8 (by decide))
  · rw [x2eq, mem, flagsMemory_canWrite]
    exact e.stackWritable 6
  · rw [x0eq, x1eq, x2eq, indexNat]
    refine ⟨e.layout.partialFlags.stateAligned, ?_, slotAlignment e 6⟩
    have h := e.layout.partialFlags.queryAligned
    change (queryAddr s).toNat % 8 = 0 at h
    omega
  · rw [x2eq]
    intro a ⟨i, address⟩ h
    have inside : Span (frame s) 64 a := subspan (offset := 48) (size := 8) (by decide) ⟨i.val, i.isLt, address⟩
    rcases h with ⟨j, bound, value⟩ | ⟨j, value⟩
    · exact e.stateFrame a ⟨j, size ▸ bound, x0eq ▸ value⟩ inside
    · rw [x1eq] at value
      exact e.queryFrame a (subspan (offset := 8) (size := 8) (by decide)
        ⟨j.val, j.isLt, value⟩) inside
  · rw [x2eq]
    intro i j eq
    exact e.frameTopic _ (subspan (offset := 48) (size := 8) (by decide) ⟨i.val, i.isLt, rfl⟩) ⟨j.val, j.isLt, eq⟩
  · exact topic_resume_apart base
  · change t.sp.toNat % 16 = 0
    rw [callee.sp]
    exact frameAligned e

def topicOffsetValue (s : State) : Addr :=
  BitVec.ofNat 64 (TopicAt.slotOffset (input s).topicTable.toNat (input s).topic.toNat)

def topicMemory (s : State) : Memory := (flagsMemory s).write64 (slot s 6) (topicOffsetValue s)

theorem returnsTopic {base : Addr} {s t : State} (e : Entry base s) (callee : FlagsReturned base s t)
    (trace : t.trace = s.trace) (amb : ambient t = ambient (s.writeReg64 .sp (frame s))) :
    ∃ u, Retires base (TopicAt.ARM64.path.map (topicAccess (topicEntry base) ∘
        TopicAt.ARM64.eventAt (topicEntry base) (topicIndexAddr s)
          (PartialFlags.offset (stateAddr s) TopicAt.topicOffsetField) (slot s 6)))
        (topicReady base s t) u ∧ TopicReturned base s u ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5] →
        u.readReg64 (.gpr i) = (topicReady base s t).readReg64 (.gpr i)) := by
  let v := topicReady base s t
  obtain ⟨u, run, pc, sp, live, _, memory, observation, other, regs⟩ := call_topic (topicBoundary e callee)
  have mem : v.mem = flagsMemory s := callee.memory
  have table : TopicAt.ARM64.tableStart v = (input s).topicTable :=
    ((flagsMemory_agree s e.stateFrame).subspan (offset := TopicAt.topicOffsetField) (size := 8)
      (by have := e.layout.topicHeader; unfold TopicAt.stateHeaderSize TopicAt.topicOffsetField at *; omega)).read64
      |> fun h => (congrArg (fun m : Memory => m.read64 (TopicAt.ARM64.tableField v)) mem).trans h
  have index : TopicAt.ARM64.indexValue v = (input s).topic :=
    (congrArg (fun m : Memory => m.read64 (topicIndexAddr s)) mem).trans
      ((flagsMemory_agree s e.queryFrame).subspan (offset := 8) (size := 8) (by decide)).read64
  refine ⟨u, run, ⟨pc, sp.trans callee.sp, live.trans callee.running, ?_, observation.trans trace,
    other.trans amb⟩, regs⟩
  rw [memory]
  unfold TopicAt.ARM64.referenceMemory TopicAt.ARM64.resultOffset
  change v.mem.write64 (slot s 6)
    (BitVec.ofNat 64 (TopicAt.slotOffset (TopicAt.ARM64.tableStart v).toNat
      (TopicAt.ARM64.indexValue v).toNat)) = topicMemory s
  rw [mem, table, index]
  rfl

end Libp2p.SendsPartial.ARM64
