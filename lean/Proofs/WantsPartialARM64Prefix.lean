import Proofs.WantsPartialARM64Calls
import Proofs.MplexHeaderARM64
import Proofs.HandleARM64Steps

namespace Libp2p.WantsPartial.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (write8_allPerm)


set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

abbrev StackWord := Fin 7

def saved (s : State) (i : StackWord) : Addr :=
  match i.val with
  | 0 => s.readReg64 .x29
  | 1 => s.readReg64 .lr
  | 2 => stateAddr s
  | 3 => queryAddr s
  | 4 => outputAddr s
  | _ => 0

def spill (s : State) (m : Memory) (i : StackWord) : Memory :=
  m.write64 (slot s i.val) (saved s i)

def savedSlots : List StackWord := [0, 1, 2, 3, 4]

def spent (s : State) (k : Nat) : Memory :=
  (savedSlots.take k).foldl (spill s) s.mem

theorem spent_full (s : State) : spent s 5 = savedMemory s := rfl

theorem spill_agree (s : State) (i : StackWord) (m : Memory)
    {a : Addr} {n : Nat} (sep : Disjoint a n (frame s) 64) :
    Agree (spill s m i) m a n := by
  apply Agree.write64 (fun _ _ => rfl)
  intro p region inSlot
  exact sep p region (subspan (show 8 * i.val + 8 ≤ 64 by have := i.isLt; omega) inSlot)

theorem spent_agree (s : State) (k : Nat) {a : Addr} {n : Nat}
    (sep : Disjoint a n (frame s) 64) : Agree (spent s k) s.mem a n := by
  unfold spent
  generalize savedSlots.take k = is
  suffices ∀ m, Agree (is.foldl (spill s) m) m a n from this _
  induction is with
  | nil => intro m; exact fun _ _ => rfl
  | cons i is ih =>
    intro m
    exact (ih (spill s m i)).trans (spill_agree s i m sep)

theorem spent_canWrite (s : State) (k : Nat) (a : Addr) (n : Nat) :
    (spent s k).canWrite a n = s.mem.canWrite a n := by
  unfold spent
  generalize savedSlots.take k = is
  suffices ∀ m, (List.foldl (spill s) m is).canWrite a n = m.canWrite a n from this _
  induction is with
  | nil => intro m; rfl
  | cons i is ih =>
    intro m
    exact (ih _).trans (by simp only [spill, Memory.write64, Memory.canWrite, write8_allPerm])

theorem spent_canRead (s : State) (k : Nat) (a : Addr) (n : Nat)
    (grant : s.mem.canRead a n = true) : (spent s k).canRead a n = true := by
  unfold spent
  generalize savedSlots.take k = is
  suffices ∀ m : Memory, m.canRead a n = true →
      (List.foldl (spill s) m is).canRead a n = true from this _ grant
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

theorem other_words (s : State) (i : StackWord) (m : Memory)
    (is : List StackWord) (notWritten : i ∉ is) :
    Agree (is.foldl (spill s) m) m (slot s i.val) 8 := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons j rest ih =>
    have apart := slots_disjoint s i j (fun e => notWritten (by simp [e]))
    exact (ih (spill s m j) (fun h => notWritten (by simp [h]))).trans
      (Agree.write64 (fun _ _ => rfl) apart)

theorem saved_word (s : State) (before after : List StackWord) (i : StackWord)
    (writes : savedSlots = before ++ i :: after) (notWritten : i ∉ after) :
    (spent s 5).read64 (slot s i.val) = saved s i := by
  have taken : savedSlots.take 5 = savedSlots := rfl
  unfold spent
  rw [taken, writes, List.foldl_append, List.foldl_cons]
  rw [(other_words s i _ after notWritten).read64]
  exact VarintLength.ARM64.read64_after_write64 _ _ _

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

theorem wrapper_step {base : Addr} {s t : State} {event : Access} (i : Fin 21)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val) (permit : granted s instructions[i.val]!)
    (effect : (program base).evalInst instructions[i.val]! s = t)
    (observation : observed s instructions[i.val]! = event) :
    Step base s t event := by
  subst t event
  apply Step.wrapper i running pc _ permit
  rw [pc]
  exact fetch loaded i

theorem spent_wrapper {base : Addr} {s : State} (e : Entry base s) (k : Nat) :
    HasImage base (spent s k) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := e.image i
  have apart : Disjoint base 84 (frame s) 64 := fun a code stack => e.frameImage a stack code
  have agree := (spent_agree s k apart).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨aligned, agree.canExec.trans executable, agree.read32.trans word⟩

/-- Exact wrapper prefix, ending at the first real call target. -/
def prefixState (base : Addr) (s : State) (i : Nat) : State :=
  if i = 0 then s else
  let p := s.writeReg64 .sp (frame s)
  let p := if 2 ≤ i then p.writeReg64 .x29 (frame s) else p
  let p := if 5 ≤ i then p.writeReg64 x2 (slot s 5) else p
  let p := if 6 ≤ i then p.writeReg64 .lr (flagsResume base) else p
  let m := spent s (if i ≤ 2 then 2 else if i ≤ 3 then 4 else 5)
  (p.setMem m).setPC (if 6 ≤ i then flagsEntry base else site base i)

def flagsReady (base : Addr) (s : State) : State := prefixState base s 6

@[simp] theorem prefix_status (base : Addr) (s : State) (i : Nat) :
    (prefixState base s i).status = s.status := by
  unfold prefixState
  repeat' first | split | rfl

theorem prefix_align (base : Addr) (s : State) (i : Nat) (after : i ≠ 0)
    (lower : 64 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    (prefixState base s i).spAligned = true := by
  apply (sp_alignment _).mpr
  have spEq : (prefixState base s i).sp = frame s := by
    unfold prefixState
    simp only [after, if_false]
    repeat' first | split | rfl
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

theorem step0 {base : Addr} {s : State} (e : Entry base s) :
    Step base s (prefixState base s 1) (site base 0, [(slot s 0, 8, true), (slot s 1, 8, true)]) := by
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
  apply wrapper_step 0 e.image e.running pc
  · change granted s instructions[0]!
    refine ⟨?_, fun _ => aligned⟩
    intro p n w member
    rw [observation] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simpa only [slot0] using w0
    · exact w1
  · have writes : spent s 2 = (s.mem.write64 (frame s) (s.readReg64 .x29)).write64
        (frame s + 8#64) (s.readReg64 .lr) := by
      unfold spent
      simp [savedSlots, spill, saved, slot]
    change (program base).evalInst instructions[0]! s = _
    rw [framePair base s aligned w0 w1]
    simp [prefixState, writes, site, e.pc]
  · exact observation


private theorem step1 {base : Addr} {s : State} (e : Entry base s) :
    Step base (prefixState base s 1) (prefixState base s 2)
      (site base 1, []) := by
  let t := prefixState base s 1
  have hm : t.mem = spent s 2 := rfl
  have pc : t.pc = site base 1 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 2
  have live : t.status = .Running := (prefix_status base s 1).trans e.running
  apply wrapper_step 1 loaded live pc
  · change granted t instructions[1]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[1]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, t, prefixState, slot, site, BitVec.add_assoc]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
  · change observed t instructions[1]! = _
    simp [observed, instructions, evalAddrMode, t, prefixState, x1, slot, BitVec.add_assoc]

private theorem prefix2 {base : Addr} {s : State} (e : Entry base s) :
    Step base (prefixState base s 2) (prefixState base s 3) (wrapperAccess base s 2) := by
  let t := prefixState base s 2
  have loaded : HasImage base t.mem := spent_wrapper e 2
  have live : t.status = .Running := (prefix_status base s 2).trans e.running
  have aligned := prefix_align base s 2 (by decide) e.stackExtent e.stackAligned
  have wa : t.mem.canWrite (t.sp + 16#64) 8 = true :=
    (spent_canWrite s 2 _ _).trans (e.stackWritable 2)
  have wb : t.mem.canWrite (t.sp + 16#64 + 8#64) 8 = true := by
    simpa [t, prefixState, slot, BitVec.add_assoc] using
      (spent_canWrite s 2 (slot s 3) 8).trans (e.stackWritable 3)
  apply wrapper_step 2 loaded live (by rfl)
  · change granted t instructions[2]!
    refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(t.sp + 16#64, 8, true), (t.sp + 16#64 + 8#64, 8, true)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
  · change (program base).evalInst (.stp .W64 .x0 x1 (.Offset .sp 16)) t = _
    rw [stackPair base t 16 .x0 x1 aligned wa wb]
    have m : spent s 4 = spill s (spill s (spent s 2) 2) 3 := by unfold spent; rfl
    simp [t, prefixState, m, spill, saved, slot, site, BitVec.add_assoc, stateAddr, queryAddr, x1]
    all_goals rfl
  · simp [observed, instructions, evalAddrMode, t, prefixState, wrapperAccess, slot, BitVec.add_assoc]

private theorem prefix3 {base : Addr} {s : State} (e : Entry base s) :
    Step base (prefixState base s 3) (prefixState base s 4) (wrapperAccess base s 3) := by
  let t := prefixState base s 3
  have loaded : HasImage base t.mem := spent_wrapper e 4
  have live : t.status = .Running := (prefix_status base s 3).trans e.running
  have aligned : t.spAligned = true := prefix_align base s 3 (by decide) e.stackExtent e.stackAligned
  have write : t.mem.canWrite (t.sp + 32#64) 8 = true :=
    (spent_canWrite s 4 _ _).trans (e.stackWritable 4)
  apply wrapper_step 3 loaded live (by rfl)
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    change (a, n, w) ∈ [(t.sp + 32#64, 8, true)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    obtain ⟨rfl, rfl, rfl⟩ := member
    exact write
  · change (program base).evalInst (.str .X64 x2 (.Offset .sp 32)) t = _
    have effect : (program base).evalInst (.str .X64 x2 (.Offset .sp 32)) t =
        (t.setMem (t.mem.write64 (t.sp + 32#64) (t.readReg64 x2))).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
        evalAddrMode, checkRegSPAligned, AddrMode.baseReg, aligned, write, Memory.writeSized]
    rw [effect]
    have m : spent s 5 = spill s (spent s 4) 4 := by unfold spent; rfl
    simp [t, prefixState, m, spill, saved, slot, site, BitVec.add_assoc, outputAddr, x2]
    all_goals rfl
  · exact rfl

private theorem prefix4 {base : Addr} {s : State} (e : Entry base s) :
    Step base (prefixState base s 4) (prefixState base s 5) (wrapperAccess base s 4) := by
  let t := prefixState base s 4
  have loaded : HasImage base t.mem := spent_wrapper e 5
  have live : t.status = .Running := (prefix_status base s 4).trans e.running
  apply wrapper_step 4 loaded live (by rfl)
  · change granted t instructions[4]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[4]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, t, prefixState, slot, site, BitVec.add_assoc, x2]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
  · rfl

private theorem prefix5 {base : Addr} {s : State} (e : Entry base s) :
    Step base (prefixState base s 5) (flagsReady base s) (wrapperAccess base s 5) := by
  let t := prefixState base s 5
  have loaded : HasImage base t.mem := spent_wrapper e 5
  have live : t.status = .Running := (prefix_status base s 5).trans e.running
  apply wrapper_step 5 loaded live (by rfl)
  · change granted t instructions[5]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst (.bl (-116)) t = _
    have h := flags_target base
    simp [Program.evalInst, execInstWithSvc, t, flagsReady, prefixState, flagsResume, site] at h ⊢
    simpa [BitVec.add_assoc] using h
  · rfl

theorem prefix_run {base : Addr} {s : State} (e : Entry base s) :
    Retires base ((List.range 6).map (wrapperAccess base s)) s (flagsReady base s) :=
  .next (step0 e) (.next (step1 e) (.next (prefix2 e) (.next (prefix3 e)
    (.next (prefix4 e) (.next (prefix5 e) (.done _))))))

end Libp2p.WantsPartial.ARM64
