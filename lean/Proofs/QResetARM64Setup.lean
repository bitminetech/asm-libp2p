import Proofs.QResetARM64Call
import Proofs.MplexHeaderARM64
import Proofs.HandleARM64Steps

namespace Libp2p.QReset.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open QEvent.ARM64 (x1 x2)
open VarintLength.ARM64 (write8_allPerm)


set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

abbrev StackWord := Fin 7

def saved (s : State) (q : Input) (i : StackWord) : Addr :=
  match i.val with
  | 0 => s.readReg64 .x29
  | 1 => s.readReg64 .lr
  | 2 => kind
  | 3 => BitVec.ofNat 64 size
  | 5 => events s
  | 6 => q.stream
  | _ => 0

def spill (s : State) (q : Input) (m : Memory) (i : StackWord) : Memory :=
  m.write64 (slot s i.val) (saved s q i)

def savedSlots : List StackWord := [0, 1, 5, 6, 2, 3]

def spent (s : State) (q : Input) (k : Nat) : Memory :=
  (savedSlots.take k).foldl (spill s q) s.mem

theorem spent_full (s : State) (q : Input) : spent s q 6 = stackWrites s q s.mem := rfl

theorem spill_agree (s : State) (q : Input) (i : StackWord) (m : Memory)
    {a : Addr} {n : Nat} (sep : Disjoint a n (frame s) 64) :
    Agree (spill s q m i) m a n := by
  apply Agree.write64 (fun _ _ => rfl)
  intro p region inSlot
  exact sep p region (subspan (show 8 * i.val + 8 ≤ 64 by have := i.isLt; omega) inSlot)

theorem spent_agree (s : State) (q : Input) (k : Nat) {a : Addr} {n : Nat}
    (sep : Disjoint a n (frame s) 64) : Agree (spent s q k) s.mem a n := by
  unfold spent
  generalize savedSlots.take k = is
  suffices ∀ m, Agree (is.foldl (spill s q) m) m a n from this _
  induction is with
  | nil => intro m; exact fun _ _ => rfl
  | cons i is ih =>
    intro m
    exact (ih (spill s q m i)).trans (spill_agree s q i m sep)

theorem spent_canWrite (s : State) (q : Input) (k : Nat) (a : Addr) (n : Nat) :
    (spent s q k).canWrite a n = s.mem.canWrite a n := by
  unfold spent
  generalize savedSlots.take k = is
  suffices ∀ m, (List.foldl (spill s q) m is).canWrite a n = m.canWrite a n from this _
  induction is with
  | nil => intro m; rfl
  | cons i is ih =>
    intro m
    exact (ih _).trans (by simp only [spill, Memory.write64, Memory.canWrite, write8_allPerm])

theorem spent_canRead (s : State) (q : Input) (k : Nat) (a : Addr) (n : Nat)
    (grant : s.mem.canRead a n = true) : (spent s q k).canRead a n = true := by
  unfold spent
  generalize savedSlots.take k = is
  suffices ∀ m : Memory, m.canRead a n = true →
      (List.foldl (spill s q) m is).canRead a n = true from this _ grant
  induction is with
  | nil => exact fun _ h => h
  | cons i is ih =>
    intro m h
    exact ih _ (write64_canRead m _ a _ n h)

theorem slots_disjoint (s : State) (i j : StackWord) (ne : i ≠ j) :
    Disjoint (slot s i.val) 8 (slot s j.val) 8 := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have addresses : frame s + BitVec.ofNat 64 (8 * i.val + x) =
      frame s + BitVec.ofNat 64 (8 * j.val + y) := by
    simpa only [slot, BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s)).mp addresses)
  have hi : 8 * i.val + x < 2^64 := by have := i.isLt; omega
  have hj : 8 * j.val + y < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at same
  exact ne (Fin.ext (by omega))

theorem other_words (s : State) (q : Input) (i : StackWord) (m : Memory)
    (is : List StackWord) (notWritten : i ∉ is) :
    Agree (is.foldl (spill s q) m) m (slot s i.val) 8 := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons j rest ih =>
    have apart := slots_disjoint s i j (fun e => notWritten (by simp [e]))
    exact (ih (spill s q m j) (fun h => notWritten (by simp [h]))).trans
      (Agree.write64 (fun _ _ => rfl) apart)

theorem saved_word (s : State) (q : Input) (before after : List StackWord) (i : StackWord)
    (writes : savedSlots = before ++ i :: after) (notWritten : i ∉ after) :
    (spent s q 6).read64 (slot s i.val) = saved s q i := by
  have taken : savedSlots.take 6 = savedSlots := rfl
  unfold spent
  rw [taken, writes, List.foldl_append, List.foldl_cons]
  rw [(other_words s q i _ after notWritten).read64]
  exact VarintLength.ARM64.read64_after_write64 _ _ _

theorem spent_wrapper {base : Addr} {s : State} {q : Input} (e : Entry base s q) (k : Nat) :
    HasImage base (spent s q k) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := e.wrapper i
  have agree := (spent_agree s q k e.wrapperFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨aligned, agree.canExec.trans executable, agree.read32.trans word⟩

theorem spent_leaf {base : Addr} {s : State} {q : Input} (e : Entry base s q) (k : Nat) :
    QEvent.ARM64.HasImage (callee base) (spent s q k) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := e.leaf i
  have agree := (spent_agree s q k e.leafFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have : i.val < 21 := i.isLt; omega)
  exact ⟨aligned, agree.canExec.trans executable, agree.read32.trans word⟩

theorem frame_nat (s : State) (lower : 64 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 64 := by
  change (s.sp - 64#64).toNat = _
  exact BitVec.toNat_sub_of_le (show 64#64 ≤ s.sp from lower)

theorem slot_nat (s : State) (i : StackWord) (lower : 64 ≤ s.sp.toNat) :
    (slot s i.val).toNat = s.sp.toNat - 64 + 8 * i.val := by
  have hi := i.isLt
  have hs := s.sp.isLt
  have hn : 8 * i.val < 2^64 := by omega
  rw [slot, BitVec.toNat_add, frame_nat s lower, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega)]

@[simp] theorem slot0 (s : State) : slot s 0 = frame s := BitVec.add_zero _

theorem wrapper_step {base : Addr} {s t : State} {event : Access} (i : Fin 17)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val) (permit : granted s instructions[i.val]!)
    (effect : (program base).evalInst instructions[i.val]! s = t)
    (observation : observed s instructions[i.val]! = event) :
    Step base s t event := by
  subst t event
  apply Step.caller i running pc _ permit
  rw [pc]
  exact fetch loaded i

/-- State after each instruction in the caller's prefix. The last index is
the exact QEvent entry, after the branch wrote the resume address to LR. -/
def setupState (base : Addr) (s : State) (q : Input) (i : Nat) : State :=
  if i = 0 then s else
  let p := s.writeReg64 .sp (frame s)
  let p := if 2 ≤ i then p.writeReg64 .x29 (frame s) else p
  let p := if 3 ≤ i then p.writeReg64 x3 (if i ≤ 4 then q.stream else kind) else p
  let p := if 6 ≤ i then p.writeReg64 x4 (BitVec.ofNat 64 size) else p
  let p := if 8 ≤ i then p.writeReg64 x1 (slot s 2) else p
  let p := if 9 ≤ i then p.writeReg64 x2 (slot s 4) else p
  let p := if 10 ≤ i then p.writeReg64 .lr (resume base) else p
  let m := spent s q (if i ≤ 3 then 2 else if i ≤ 6 then 4 else 6)
  (p.setMem m).setPC (if 10 ≤ i then callee base else site base i)

def ready (base : Addr) (s : State) (q : Input) : State := setupState base s q 10

@[simp] theorem setup_status (base : Addr) (s : State) (q : Input) (i : Nat) :
    (setupState base s q i).status = s.status := by
  have write (s : State) (r : Reg) (v : Addr) : (s.writeReg64 r v).status = s.status := by
    cases r <;> rfl
  have update (s : State) (m : Memory) (pc : Addr) :
      ((s.setMem m).setPC pc).status = s.status := rfl
  have choose (c : Prop) [Decidable c] (s t : State) :
      (if c then s else t).status = (if c then s.status else t.status) := by split <;> rfl
  simp only [setupState, write, update, choose, ite_self]

theorem setup_align (base : Addr) (s : State) (q : Input) (i : Nat) (after : i ≠ 0)
    (lower : 64 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    (setupState base s q i).spAligned = true := by
  apply (sp_alignment _).mpr
  have spEq : (setupState base s q i).sp = frame s := by
    unfold setupState
    simp only [after, if_false]
    split <;> split <;> split <;> split <;> split <;> split <;> rfl
  rw [spEq, frame_nat s lower]
  omega

theorem stackPair (base : Addr) (s : State) (offset : Addr) (a b : Reg)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + offset) 8 = true)
    (w1 : s.mem.canWrite (s.sp + offset + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset .sp offset)) s =
      (s.setMem ((s.mem.write64 (s.sp + offset) (s.readReg64 a)).write64
        (s.sp + offset + 8) (s.readReg64 b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem framePair (base : Addr) (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (frame s) 8 = true)
    (w1 : s.mem.canWrite (frame s + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64
        (frame s + 8) (s.readReg64 .lr))).writeReg64 .sp (frame s)).advancePC := by
  have bits : frame s = s.sp + 18446744073709551552#64 := by
    change s.sp - 64#64 = _
    rw [BitVec.sub_eq_add_neg]
    rfl
  rw [bits] at w0 w1 ⊢
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write
attribute [local irreducible] spent

theorem step0 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base s (setupState base s q 1) (site base 0, [(slot s 0, 8, true), (slot s 1, 8, true)]) := by
  have w0 : s.mem.canWrite (frame s) 8 = true := by
    have h := e.stackWritable 0
    change s.mem.canWrite (slot s 0) 8 = true at h
    simpa only [slot0] using h
  have w1 : s.mem.canWrite (frame s + 8#64) 8 = true := e.stackWritable 1
  have aligned := (sp_alignment s).mpr e.stackAligned
  have pc : s.pc = site base 0 := by simpa [site] using e.pc
  have observation : observed s instructions[0]! =
      (site base 0, [(slot s 0, 8, true), (slot s 1, 8, true)]) := by
    simp [observed, instructions, evalAddrMode, frame, BitVec.sub_eq_add_neg, slot, site, e.pc,
      BitVec.add_assoc]
  apply wrapper_step 0 e.wrapper e.running pc
  · change granted s instructions[0]!
    refine ⟨?_, fun _ => aligned⟩
    intro p n w member
    rw [observation] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simpa only [slot0] using w0
    · exact w1
  · have writes : spent s q 2 = (s.mem.write64 (frame s) (s.readReg64 .x29)).write64
        (frame s + 8#64) (s.readReg64 .lr) := by
      unfold spent
      simp [savedSlots, spill, saved, slot]
    change (program base).evalInst instructions[0]! s = _
    rw [framePair base s aligned w0 w1]
    simp [setupState, writes, site, e.pc]
  · exact observation


private theorem step1 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base (setupState base s q 1) (setupState base s q 2)
      (site base 1, []) := by
  let t := setupState base s q 1
  have hm : t.mem = spent s q 2 := rfl
  have pc : t.pc = site base 1 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 2
  have live : t.status = .Running := (setup_status base s q 1).trans e.running
  apply wrapper_step 1 loaded live pc
  · change granted t instructions[1]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[1]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, t, setupState, slot, site, BitVec.add_assoc]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
  · change observed t instructions[1]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1, slot, BitVec.add_assoc]

private theorem step2 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base (setupState base s q 2) (setupState base s q 3)
      (site base 2, [(inputAddress s, 8, false)]) := by
  let t := setupState base s q 2
  have hm : t.mem = spent s q 2 := rfl
  have pc : t.pc = site base 2 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 2
  have live : t.status = .Running := (setup_status base s q 2).trans e.running
  apply wrapper_step 2 loaded live pc

  · change granted t instructions[2]!
    refine ⟨?_, by simp [instructions, AddrMode.baseReg, x1]⟩
    intro a n w member
    have seen : (observed t instructions[2]!).2 = [(inputAddress s, 8, false)] := by
      simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1]
    rw [seen] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩
    rw [hm]
    exact spent_canRead s q 2 _ _ e.inputReadable
  · change (program base).evalInst instructions[2]! t = _
    have h : t.mem.canRead (inputAddress s) 8 = true := hm ▸ spent_canRead s q 2 _ _ e.inputReadable
    have input : t.mem.read64 (inputAddress s) = q.stream := by
      rw [hm, (spent_agree s q 2 e.inputFrame).read64, e.inputWord]
    have address : t.regs.regs 1#5 = inputAddress s := rfl
    have effect : (program base).evalInst instructions[2]! t =
        (t.writeReg64 x3 (q.stream)).advancePC := by
      simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, h, Memory.readSized, State.writeReg,
        x1, x3, address, input]
    rw [effect]
    simp [t, setupState, site, BitVec.add_assoc]
  · change observed t instructions[2]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1, slot, BitVec.add_assoc]

private theorem step3 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base (setupState base s q 3) (setupState base s q 4)
      (site base 3, [(slot s 5, 8, true), (slot s 6, 8, true)]) := by
  let t := setupState base s q 3
  have hm : t.mem = spent s q 2 := rfl
  have pc : t.pc = site base 3 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 2
  have live : t.status = .Running := (setup_status base s q 3).trans e.running
  apply wrapper_step 3 loaded live pc
  · change granted t instructions[3]!
    have aligned : t.spAligned = true := setup_align base s q 3 (by decide) e.frameExtent e.stackAligned
    refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    have seen : (observed t instructions[3]!).2 = [(slot s 5, 8, true), (slot s 6, 8, true)] := by
      simp [observed, instructions, evalAddrMode, t, setupState, slot, BitVec.add_assoc]
    rw [seen] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [hm]
      exact (spent_canWrite s q 2 _ _).trans (e.stackWritable 5)
    · rw [hm]
      exact (spent_canWrite s q 2 _ _).trans (e.stackWritable 6)
  · change (program base).evalInst (.stp .W64 .x0 x3 (.Offset .sp 40)) t = _
    have aligned : t.spAligned = true := setup_align base s q 3 (by decide) e.frameExtent e.stackAligned
    have wa : t.mem.canWrite (t.sp + 40#64) 8 = true :=
      hm ▸ (spent_canWrite s q 2 _ _).trans (e.stackWritable 5)
    have wb : t.mem.canWrite (t.sp + 40#64 + 8#64) 8 = true := by
      have h := (spent_canWrite s q 2 _ _).trans (e.stackWritable 6)
      rw [hm]
      simpa [t, setupState, slot, BitVec.add_assoc] using h
    have m : spent s q 4 = spill s q (spill s q (spent s q 2) 5) 6 := by
      unfold spent
      rfl
    rw [stackPair base t 40 .x0 x3 aligned wa wb]
    simp [t, setupState, m, spill, saved, slot, site, BitVec.add_assoc, events, Fin.val_ofNat]
    rfl
  · change observed t instructions[3]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1, slot, BitVec.add_assoc]

private theorem step4 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base (setupState base s q 4) (setupState base s q 5)
      (site base 4, []) := by
  let t := setupState base s q 4
  have hm : t.mem = spent s q 4 := rfl
  have pc : t.pc = site base 4 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 4
  have live : t.status = .Running := (setup_status base s q 4).trans e.running
  apply wrapper_step 4 loaded live pc
  · change granted t instructions[4]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[4]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, State.writeReg, x3, x4, t, setupState, kind, size, site, BitVec.add_assoc]
    funext i
    by_cases h : i = 3#5 <;> simp [h]
  · change observed t instructions[4]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1, slot, BitVec.add_assoc]

private theorem step5 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base (setupState base s q 5) (setupState base s q 6)
      (site base 5, []) := by
  let t := setupState base s q 5
  have hm : t.mem = spent s q 4 := rfl
  have pc : t.pc = site base 5 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 4
  have live : t.status = .Running := (setup_status base s q 5).trans e.running
  apply wrapper_step 5 loaded live pc
  · change granted t instructions[5]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[5]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, State.writeReg, x3, x4, t, setupState, kind, size, site, BitVec.add_assoc]
  · change observed t instructions[5]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1, slot, BitVec.add_assoc]

private theorem step6 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base (setupState base s q 6) (setupState base s q 7)
      (site base 6, [(slot s 2, 8, true), (slot s 3, 8, true)]) := by
  let t := setupState base s q 6
  have hm : t.mem = spent s q 4 := rfl
  have pc : t.pc = site base 6 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 4
  have live : t.status = .Running := (setup_status base s q 6).trans e.running
  apply wrapper_step 6 loaded live pc
  · change granted t instructions[6]!
    have aligned : t.spAligned = true := setup_align base s q 6 (by decide) e.frameExtent e.stackAligned
    refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    have seen : (observed t instructions[6]!).2 = [(slot s 2, 8, true), (slot s 3, 8, true)] := by
      simp [observed, instructions, evalAddrMode, t, setupState, slot, BitVec.add_assoc]
    rw [seen] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [hm]
      exact (spent_canWrite s q 4 _ _).trans (e.stackWritable 2)
    · rw [hm]
      exact (spent_canWrite s q 4 _ _).trans (e.stackWritable 3)
  · change (program base).evalInst (.stp .W64 x3 x4 (.Offset .sp 16)) t = _
    have aligned : t.spAligned = true := setup_align base s q 6 (by decide) e.frameExtent e.stackAligned
    have wa : t.mem.canWrite (t.sp + 16#64) 8 = true :=
      hm ▸ (spent_canWrite s q 4 _ _).trans (e.stackWritable 2)
    have wb : t.mem.canWrite (t.sp + 16#64 + 8#64) 8 = true := by
      have h := (spent_canWrite s q 4 _ _).trans (e.stackWritable 3)
      rw [hm]
      simpa [t, setupState, slot, BitVec.add_assoc] using h
    have m : spent s q 6 = spill s q (spill s q (spent s q 4) 2) 3 := by
      unfold spent
      rfl
    rw [stackPair base t 16 x3 x4 aligned wa wb]
    simp [t, setupState, m, spill, saved, slot, site, BitVec.add_assoc, events, Fin.val_ofNat]
    rfl
  · change observed t instructions[6]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1, slot, BitVec.add_assoc]

private theorem step7 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base (setupState base s q 7) (setupState base s q 8)
      (site base 7, []) := by
  let t := setupState base s q 7
  have hm : t.mem = spent s q 6 := rfl
  have pc : t.pc = site base 7 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 6
  have live : t.status = .Running := (setup_status base s q 7).trans e.running
  apply wrapper_step 7 loaded live pc
  · change granted t instructions[7]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[7]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, t, setupState, slot, site, BitVec.add_assoc]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
  · change observed t instructions[7]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1, slot, BitVec.add_assoc]

private theorem step8 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base (setupState base s q 8) (setupState base s q 9)
      (site base 8, []) := by
  let t := setupState base s q 8
  have hm : t.mem = spent s q 6 := rfl
  have pc : t.pc = site base 8 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 6
  have live : t.status = .Running := (setup_status base s q 8).trans e.running
  apply wrapper_step 8 loaded live pc
  · change granted t instructions[8]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[8]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, t, setupState, slot, site, BitVec.add_assoc]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
  · change observed t instructions[8]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1, slot, BitVec.add_assoc]

private theorem step9 {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Step base (setupState base s q 9) (setupState base s q 10)
      (site base 9, []) := by
  let t := setupState base s q 9
  have hm : t.mem = spent s q 6 := rfl
  have pc : t.pc = site base 9 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 6
  have live : t.status = .Running := (setup_status base s q 9).trans e.running
  apply wrapper_step 9 loaded live pc
  · change granted t instructions[9]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (t.writeReg64 .lr (t.pc + 4)).setPC (t.pc + (-212#64)) = _
    rw [pc, call_target]
    simp [t, setupState, site, resume, BitVec.add_assoc]
  · change observed t instructions[9]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, inputAddress, x1, slot, BitVec.add_assoc]

theorem prefix_run {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    Retires base (setupTrace base s) s (ready base s q) := by
  exact .next (step0 e)
    (.next (step1 e)
    (.next (step2 e)
    (.next (step3 e)
    (.next (step4 e)
    (.next (step5 e)
    (.next (step6 e)
    (.next (step7 e)
    (.next (step8 e)
    (.next (step9 e) (.done _))))))))))

theorem ready_state (base : Addr) (s : State) (q : Input) :
    (ready base s q).readReg64 .x0 = events s := rfl

theorem ready_input (base : Addr) (s : State) (q : Input) :
    (ready base s q).readReg64 x1 = slot s 2 := rfl

theorem ready_offset (base : Addr) (s : State) (q : Input) :
    (ready base s q).readReg64 x2 = slot s 4 := rfl

theorem ready_link (base : Addr) (s : State) (q : Input) :
    (ready base s q).readReg64 .lr = resume base := rfl

theorem ready_memory (base : Addr) (s : State) (q : Input) :
    (ready base s q).mem = spent s q 6 := rfl

private theorem part {s : State} (i : StackWord) {a : Addr}
    (within : Span (slot s i.val) 8 a) : Span (frame s) 64 a :=
  subspan (show 8 * i.val + 8 ≤ 64 by have := i.isLt; omega) within

private theorem queue_header_fits (q : Input) (layout : QRoom.EventListCapacity q.header) :
    24 ≤ q.header.size.toNat := by
  have := layout.2.1
  unfold QRoom.headerBytes at this
  omega

private theorem slot_next (s : State) : slot s 2 + (8 : Addr) = slot s 3 := by
  simp [slot, BitVec.add_assoc]

private theorem resume_apart (base : Addr) (i : Fin 21) :
    resume base ≠ callee base + BitVec.ofNat 64 (4 * i.val) := by
  intro same
  change base + 40#64 = base - 176#64 + BitVec.ofNat 64 (4 * i.val) at same
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
  have cancel := (BitVec.add_right_inj base).mp same
  have moved := congrArg (fun a => 176#64 + a) cancel
  change 176#64 + 40#64 = 176#64 + ((-176#64) + BitVec.ofNat 64 (4 * i.val)) at moved
  rw [← BitVec.add_assoc, show 176#64 + (-176#64) = 0#64 from rfl, BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  change 280 = (BitVec.ofNat 64 (4 * i.val)).toNat at n
  have bound : 4 * i.val < 2^64 := by have := i.isLt; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at n
  have := i.isLt
  omega

theorem entry_reservation {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    QEvent.ARM64.Entry (callee base) (ready base s q) (reservation q) := by
  let t := ready base s q
  have hm := ready_memory base s q
  have out : QEvent.ARM64.outputAddr t = slot s 4 := rfl
  have ink : QEvent.ARM64.inputAddr t = slot s 2 := rfl
  have nxt : QEvent.ARM64.inputAddr t + 8 = slot s 3 := (congrArg (· + 8) ink).trans (slot_next s)
  have stack (i : StackWord) : (slot s i.val).toNat % 8 = 0 := by
    rw [slot_nat s i e.frameExtent]
    have := e.stackAligned
    have := e.frameExtent
    omega
  have wr (i : StackWord) : (spent s q 6).canWrite (slot s i.val) 8 = true :=
    (spent_canWrite s q 6 _ _).trans (e.stackWritable i)
  have rd (i : StackWord) : (spent s q 6).canRead (slot s i.val) 8 = true :=
    spent_canRead s q 6 _ _ (e.stackReadable i)
  have bound := queue_header_fits q e.queueLayout
  refine
    { layout := reservation_layout q e.queueLayout
      loaded := hm ▸ spent_leaf e 6
      running := (setup_status base s q 10).trans e.running
      pc := rfl
      stateSpan := e.stateExtent
      inputSpan := ?_
      outputSpan := ?_
      stateAligned := e.stateAligned
      inputAligned := stack 2
      outputAligned := stack 4
      stackAligned := ?_
      returnOutside := resume_apart base
      stateCode := ?_
      stateInput := ?_
      outputState := ?_
      outputInput := ?_
      outputCode := ?_
      kindReadable := rd 2
      requestReadable := ?_
      sizeReadable := hm ▸ spent_canRead s q 6 _ _ e.sizeReadable
      countReadable := hm ▸ spent_canRead s q 6 _ _ e.countReadable
      kindWord := saved_word s q [0, 1, 5, 6] [3] 2 rfl (by decide)
      requestWord := ?_
      sizeWord := ?_
      countWord := ?_
      countWritable := ?_
      headerSizeWritable := ?_
      headerKindWritable := ?_
      lastWritable := ?_
      outputWritable := fun _ => wr 4 }
  · change (slot s 2).toNat + 16 ≤ 2^64
    have nat := slot_nat s 2 e.frameExtent
    change (slot s 2).toNat = s.sp.toNat - 64 + 16 at nat
    rw [nat]
    have := e.frameExtent
    have := s.sp.isLt
    omega
  · change (slot s 4).toNat + 8 ≤ 2^64
    have nat := slot_nat s 4 e.frameExtent
    change (slot s 4).toNat = s.sp.toNat - 64 + 32 at nat
    rw [nat]
    have := e.frameExtent
    have := s.sp.isLt
    omega
  · change (frame s).toNat % 16 = 0
    rw [frame_nat s e.frameExtent]
    have := e.frameExtent
    have := e.stackAligned
    omega
  · intro i j hit
    exact e.stateLeaf _ ⟨i.val, i.isLt, rfl⟩ ⟨j.val, j.isLt, hit⟩
  · intro i j hit
    exact e.stateFrame _ ⟨i.val, i.isLt, rfl⟩
      (subspan (offset := 16) (by decide : 16 + 16 ≤ 64) ⟨j.val, j.isLt, hit⟩)
  · intro i j hit
    exact e.stateFrame _ ⟨j.val, j.isLt, hit⟩ (part 4 ⟨i.val, i.isLt, rfl⟩)
  · intro i j hit
    have separate : Disjoint (slot s 4) 8 (slot s 2) 16 := by
      intro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
      have same : (32 : Addr) + BitVec.ofNat 64 x = (16 : Addr) + BitVec.ofNat 64 y := by
        apply (BitVec.add_right_inj (frame s)).mp
        simpa [slot, BitVec.add_assoc] using ax.symm.trans ay
      have n := congrArg BitVec.toNat same
      have xw : 32 + x < 2^64 := by omega
      have yw : 16 + y < 2^64 := by omega
      have xx : x < 2^64 := by omega
      have yy : y < 2^64 := by omega
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt xx, Nat.mod_eq_of_lt yy,
        show (32 : Addr).toNat = 32 from rfl, show (16 : Addr).toNat = 16 from rfl,
        Nat.mod_eq_of_lt xw, Nat.mod_eq_of_lt yw] at n
      omega
    exact separate _ ⟨i.val, i.isLt, rfl⟩ ⟨j.val, j.isLt, hit⟩
  · intro i j hit
    exact e.leafFrame _ ⟨j.val, j.isLt, hit⟩ (part 4 ⟨i.val, i.isLt, rfl⟩)
  · change t.mem.canRead (QEvent.ARM64.inputAddr t + 8) 8 = true
    rw [nxt, hm]
    exact rd 3
  · change t.mem.read64 (QEvent.ARM64.inputAddr t + 8) = _
    rw [nxt, hm]
    exact saved_word s q [0, 1, 5, 6, 2] [] 3 rfl (by decide)
  · change (spent s q 6).read64 (queueWord s 0) = _
    have word := ((spent_agree s q 6 e.stateFrame).subspan (offset := 0) (size := 8) (by omega)).read64
    change (spent s q 6).read64 (queueWord s 0) = s.mem.read64 (queueWord s 0) at word
    exact word.trans e.sizeWord
  · change (spent s q 6).read64 (queueWord s 16) = _
    have word := ((spent_agree s q 6 e.stateFrame).subspan (offset := 16) (size := 8) (by omega)).read64
    change (spent s q 6).read64 (queueWord s 16) = s.mem.read64 (queueWord s 16) at word
    exact word.trans e.countWord
  · intro fits
    exact (spent_canWrite s q 6 _ _).trans (e.countWritable ((reservation_fits q e.queueLayout).mp fits))
  · intro fits
    exact (spent_canWrite s q 6 _ _).trans (e.recordWritable ((reservation_fits q e.queueLayout).mp fits) 0)
  · intro fits
    exact (spent_canWrite s q 6 _ _).trans (e.recordWritable ((reservation_fits q e.queueLayout).mp fits) 1)
  · intro fits
    change (spent s q 6).canWrite (queueWord s (reservation q).last) 8 = true
    rw [reservation_last]
    exact (spent_canWrite s q 6 _ _).trans (e.recordWritable ((reservation_fits q e.queueLayout).mp fits) 3)

end Libp2p.QReset.ARM64
