import Requirements.OnSentARM64
import Proofs.MplexHeaderARM64

namespace Libp2p.OnSent.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree)
open Slot.ARM64 (x2)
open VarintLength.ARM64 (write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

private theorem lowerFrame (s : State) : s.sp - 96 + 48 = frame s := by
  simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem stackWord_address (s : State) (i : Nat) :
    stackWord s i = s.sp - 96 + BitVec.ofNat 64 (8 * (6+i)) := by
  rw [stackWord, ← lowerFrame, BitVec.add_assoc]
  congr 1
  rw [show 8 * (6 + i) = 48 + 8*i by omega, BitVec.ofNat_add]
  rfl

private theorem write_stack {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) (i : Fin 5) : s.mem.canWrite (stackWord s i.val) 8 = true := by
  rw [stackWord_address]
  exact e.stackWrite ⟨6 + i.val, by have := i.isLt; omega⟩

def saved (s : State) (i : Fin 4) : Word :=
  match i.val with
  | 0 => s.readReg64 .x29
  | 1 => s.readReg64 .lr
  | 2 => node s
  | _ => input s

def spill (s : State) (m : Memory) (i : Fin 4) : Memory :=
  m.write64 (stackWord s i.val) (saved s i)

def spent (s : State) (k : Nat) : Memory :=
  (([0, 1, 2, 3] : List (Fin 4)).take k).foldl (spill s) s.mem

theorem spent_full (s : State) : spent s 4 = spills s := rfl

theorem spent_agree (s : State) (k : Nat) {a : Word} {n : Nat}
    (sep : Disjoint a n (s.sp - 96) 96) : Agree (spent s k) s.mem a n := by
  unfold spent
  generalize ([0, 1, 2, 3] : List (Fin 4)).take k = is
  suffices ∀ m, Agree (is.foldl (spill s) m) m a n from this _
  induction is with
  | nil => intro m; exact fun _ _ => rfl
  | cons i is ih =>
    intro m
    apply (ih (spill s m i)).trans
    apply Agree.write64 (fun _ _ => rfl)
    rw [stackWord_address]
    intro p hp h
    exact sep p hp (subspan (show 8 * (6 + i.val) + 8 ≤ 96 by have := i.isLt; omega) h)

theorem spent_canWrite (s : State) (k : Nat) (a : Word) (n : Nat) :
    (spent s k).canWrite a n = s.mem.canWrite a n := by
  unfold spent
  generalize ([0, 1, 2, 3] : List (Fin 4)).take k = is
  suffices ∀ m, (List.foldl (spill s) m is).canWrite a n = m.canWrite a n from this _
  induction is with
  | nil => intro m; rfl
  | cons i is ih =>
    intro m
    exact (ih _).trans (by simp only [spill, Memory.write64, Memory.canWrite, write8_allPerm])

theorem spent_wrapper {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) (k : Nat) : HasImage base (spent s k) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := e.wrapper i
  have agree := (spent_agree s k e.wrapperFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨aligned, agree.canExec.trans executable, agree.read32.trans word⟩

theorem wrapper_step {base : Word} {s t : State} {event : Access} (i : Fin 21)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val) (permit : granted s instructions[i.val]!)
    (effect : (program base).evalInst instructions[i.val]! s = t)
    (observation : observed s instructions[i.val]! = event) :
    Step base s t event := by
  subst t event
  apply Step.caller i running pc _ permit
  rw [pc]
  exact fetch loaded i

def setupState (base : Word) (s : State) (i : Nat) : State :=
  if i = 0 then s else
  let p := s.writeReg64 .sp (frame s)
  let p := if 2 ≤ i then p.writeReg64 .x29 (frame s) else p
  let p := if 4 ≤ i then p.writeReg64 .x1 (input s + 16) else p
  let p := if 5 ≤ i then p.writeReg64 x2 (stackWord s 4) else p
  let p := if 6 ≤ i then p.writeReg64 .lr (site base 6) else p
  let m := spent s (if i ≤ 2 then 2 else 4)
  (p.setMem m).setPC (if 6 ≤ i then conn base else site base i)

theorem setup_ready (base : Word) (s : State) :
    setupState base s 6 = calleeEntryState base s := rfl

private theorem setup_status (base : Word) (s : State) (i : Nat) :
    (setupState base s i).status = s.status := by
  have write (s : State) (r : Reg) (v : Word) : (s.writeReg64 r v).status = s.status := by
    cases r <;> rfl
  have update (s : State) (m : Memory) (pc : Word) :
      ((s.setMem m).setPC pc).status = s.status := rfl
  have choose (c : Prop) [Decidable c] (s t : State) :
      (if c then s else t).status = (if c then s.status else t.status) := by split <;> rfl
  simp only [setupState, write, update, choose, ite_self]

theorem frame_nat (s : State) (lower : 48 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 48 :=
  BitVec.toNat_sub_of_le (show 48#64 ≤ s.sp from lower)

private theorem frame_align (s : State) (lower : 48 ≤ s.sp.toNat)
    (aligned : s.sp.toNat % 16 = 0) : (frame s).toNat % 16 = 0 := by
  rw [frame_nat s lower]
  omega

private theorem setup_align (base : Word) (s : State) (i : Nat) (after : i ≠ 0)
    (lower : 48 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    (setupState base s i).spAligned = true := by
  apply (sp_alignment _).mpr
  have spEq : (setupState base s i).sp = frame s := by
    unfold setupState
    simp only [after, if_false]
    split <;> split <;> split <;> split <;> rfl
  rw [spEq]
  exact frame_align s lower aligned

theorem stackPair (base : Word) (s : State) (offset : Word) (a b : Reg)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + offset) 8 = true)
    (w1 : s.mem.canWrite (s.sp + offset + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset .sp offset)) s =
      (s.setMem ((s.mem.write64 (s.sp + offset) (s.readReg64 a)).write64
        (s.sp + offset + 8) (s.readReg64 b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem framePair (base : Word) (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (frame s) 8 = true)
    (w1 : s.mem.canWrite (frame s + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64
        (frame s + 8) (s.readReg64 .lr))).writeReg64 .sp (frame s)).advancePC := by
  have bits : frame s = s.sp + 18446744073709551568#64 := by
    change s.sp - 48#64 = _
    rw [BitVec.sub_eq_add_neg]
    rfl
  rw [bits] at w0 w1 ⊢
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write
attribute [local irreducible] spent

private theorem step0 {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    Step base s (setupState base s 1)
      (site base 0, [(stackWord s 0, 8, true), (stackWord s 1, 8, true)]) := by
  have w0 : s.mem.canWrite (frame s) 8 = true := by
    have h : s.mem.canWrite (frame s + 0#64) 8 = true := write_stack e 0
    simpa only [BitVec.add_zero] using h
  have w1 : s.mem.canWrite (frame s + 8#64) 8 = true := write_stack e 1
  have aligned := (sp_alignment s).mpr e.alignedStack
  have pc : s.pc = site base 0 := by simpa [site] using e.entryPC
  have observation : observed s instructions[0]! =
      (site base 0, [(stackWord s 0, 8, true), (stackWord s 1, 8, true)]) := by
    simp [observed, instructions, evalAddrMode, frame, BitVec.sub_eq_add_neg, stackWord, site,
      e.entryPC, BitVec.add_assoc]
  apply wrapper_step 0 e.wrapper e.running pc
  · change granted s instructions[0]!
    refine ⟨?_, fun _ => aligned⟩
    intro p n w member
    rw [observation] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact write_stack e 0
    · exact write_stack e 1
  · have writes : spent s 2 = (s.mem.write64 (frame s) (s.readReg64 .x29)).write64
        (frame s + 8#64) (s.readReg64 .lr) := by
      unfold spent
      simp [spill, saved, stackWord]
    change (program base).evalInst instructions[0]! s = _
    rw [framePair base s aligned w0 w1]
    simp [setupState, writes, site, e.entryPC]
  · exact observation

private theorem step1 {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    Step base (setupState base s 1) (setupState base s 2) (site base 1, []) := by
  let t := setupState base s 1
  have hm : t.mem = spent s 2 := rfl
  have pc : t.pc = site base 1 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 2
  have live : t.status = .Running := (setup_status base s 1).trans e.running
  apply wrapper_step 1 loaded live pc
  · change granted t instructions[1]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[1]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, t, setupState, stackWord, site, BitVec.add_assoc,
      x2]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
  · rfl

private theorem step2 {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    Step base (setupState base s 2) (setupState base s 3) (site base 2, [(stackWord s 2, 8, true), (stackWord s 3, 8, true)]) := by
  let t := setupState base s 2
  have hm : t.mem = spent s 2 := rfl
  have pc : t.pc = site base 2 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 2
  have live : t.status = .Running := (setup_status base s 2).trans e.running
  apply wrapper_step 2 loaded live pc
  · change granted t instructions[2]!
    have aligned := setup_align base s 2 (by decide) (by have := e.frameExtent; omega) e.alignedStack
    refine ⟨?_, fun _ => aligned⟩
    intro a n w member
    have seen : (observed t instructions[2]!).2 =
        [(stackWord s 2, 8, true), (stackWord s 3, 8, true)] := by
      simp [observed, instructions, evalAddrMode, t, setupState, stackWord, BitVec.add_assoc]
    rw [seen] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hm ▸ (spent_canWrite s 2 _ _).trans (write_stack e 2)
    · exact hm ▸ (spent_canWrite s 2 _ _).trans (write_stack e 3)
  · change (program base).evalInst (.stp .W64 .x0 .x1 (.Offset .sp 16)) t = _
    have aligned := setup_align base s 2 (by decide) (by have := e.frameExtent; omega) e.alignedStack
    have wa : t.mem.canWrite (t.sp + 16#64) 8 = true :=
      hm ▸ (spent_canWrite s 2 _ _).trans (write_stack e 2)
    have addr : t.sp + 16#64 + 8#64 = stackWord s 3 := by
      rw [BitVec.add_assoc]
      rfl
    have wb : t.mem.canWrite (t.sp + 16#64 + 8#64) 8 = true := by
      rw [addr, hm]
      exact (spent_canWrite s 2 _ _).trans (write_stack e 3)
    have m : spent s 4 = spill s (spill s (spent s 2) 2) 3 := by
      unfold spent
      rfl
    rw [stackPair base t 16 .x0 .x1 aligned wa wb]
    simp [t, setupState, m, spill, saved, stackWord, site, BitVec.add_assoc]
    rfl
  · change observed t instructions[2]! = _
    simp [observed, instructions, evalAddrMode, t, setupState, stackWord, BitVec.add_assoc]

private theorem step3 {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    Step base (setupState base s 3) (setupState base s 4) (site base 3, []) := by
  let t := setupState base s 3
  have hm : t.mem = spent s 4 := rfl
  have pc : t.pc = site base 3 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 4
  have live : t.status = .Running := (setup_status base s 3).trans e.running
  apply wrapper_step 3 loaded live pc
  · change granted t instructions[3]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[3]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, t, setupState, stackWord, site, BitVec.add_assoc,
      x2]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
  · rfl

private theorem step4 {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    Step base (setupState base s 4) (setupState base s 5) (site base 4, []) := by
  let t := setupState base s 4
  have hm : t.mem = spent s 4 := rfl
  have pc : t.pc = site base 4 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 4
  have live : t.status = .Running := (setup_status base s 4).trans e.running
  apply wrapper_step 4 loaded live pc
  · change granted t instructions[4]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (program base).evalInst instructions[4]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, AddWithCarry64, t, setupState, stackWord, site, BitVec.add_assoc,
      x2]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
  · rfl

private theorem step5 {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) :
    Step base (setupState base s 5) (setupState base s 6) (site base 5, []) := by
  let t := setupState base s 5
  have hm : t.mem = spent s 4 := rfl
  have pc : t.pc = site base 5 := rfl
  have loaded : HasImage base t.mem := hm ▸ spent_wrapper e 4
  have live : t.status = .Running := (setup_status base s 5).trans e.running
  apply wrapper_step 5 loaded live pc
  · change granted t instructions[5]!
    exact ⟨by simp [observed, instructions], trivial⟩
  · change (t.writeReg64 .lr (t.pc + 4)).setPC (t.pc + (-26500#64)) = _
    rw [pc, call_edge]
    have resume : site base 5 + 4 = site base 6 := by
      simp only [site, BitVec.add_assoc]
      rfl
    rw [resume]
    rfl
  · rfl

theorem prefix_run {base : Word} {s : State} {extent : Nat} {g : Conn.Geometry}
    (e : Entry base s extent g) : Retires base (setupTrace base s) s (calleeEntryState base s) := by
  rw [← setup_ready]
  exact .next (step0 e) (.next (step1 e) (.next (step2 e) (.next (step3 e)
    (.next (step4 e) (.next (step5 e) (.done _))))))

end Libp2p.OnSent.ARM64
