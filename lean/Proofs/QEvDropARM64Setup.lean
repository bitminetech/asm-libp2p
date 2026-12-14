import Proofs.QEvDropARM64Copy
import Proofs.QEvDropARM64ScanPath
import Proofs.MplexHeaderARM64

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def savedMemory (s : State) : Memory :=
  (s.mem.write64 (slot s 0) (s.readReg64 .x29)).write64 (slot s 8) (s.readReg64 .lr)

private theorem saved_agree {s : State} {a : Addr} {n : Nat}
    (apart : Disjoint a n (frame s) 80) : Agree (savedMemory s) s.mem a n := by
  have first : Disjoint a n (slot s 0) 8 := by
    intro p inside atSlot
    exact apart p inside (subspan (show 0 + 8 ≤ 80 by decide) atSlot)
  have second : Disjoint a n (slot s 8) 8 := by
    intro p inside atSlot
    exact apart p inside (subspan (show 8 + 8 ≤ 80 by decide) atSlot)
  unfold savedMemory
  exact (Agree.write64 (fun _ _ => rfl) second).trans (Agree.write64 (fun _ _ => rfl) first)

private theorem saved_header {base : Addr} {s : State} {records : Events} {accepted : Nat}
    (e : Entry base s records accepted) : scanHeaders (savedMemory s) (partAddress s) 0 records := by
  have lift (cursor : Nat) (remaining : Events)
      (bound : cursor + byteCount remaining ≤ capacity)
      (headers : scanHeaders s.mem (partAddress s) cursor remaining) :
      scanHeaders (savedMemory s) (partAddress s) cursor remaining := by
    induction remaining generalizing cursor with
    | nil => trivial
    | cons record rest ih =>
      obtain ⟨min, read, value, tail⟩ := headers
      have bound' : cursor + record.length + byteCount rest ≤ capacity := by
        simpa [byteCount, Nat.add_assoc] using bound
      have sub : 24 + cursor + 8 ≤ partOffset + capacity := by
        unfold partOffset
        omega
      have agree := (saved_agree e.stateFrame).subspan (offset := 24 + cursor) (size := 8) sub
      have address : stateAddress s + BitVec.ofNat 64 (24 + cursor) =
          partAddress s + BitVec.ofNat 64 cursor := by
        rw [BitVec.ofNat_add]
        simp [partAddress, BitVec.add_assoc]
      rw [address] at agree
      exact ⟨min, agree.canRead.trans read, agree.read64.trans value, ih _ bound' tail⟩
  exact lift 0 records (by simpa using e.valid.1) e.headers

private theorem saved_wrapper {base : Addr} {s : State} {records : Events} {accepted : Nat}
    (e : Entry base s records accepted) : HasImage base (savedMemory s) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := e.wrapper i
  have agree := (saved_agree e.wrapperFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨aligned, agree.canExec.trans executable, agree.read32.trans word⟩

theorem wrapper_step {base : Addr} {s t : State} {event : Copy.ARM64.Event} (i : Fin 31)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val) (permit : granted s instructions[i.val]!)
    (effect : (program base).evalInst instructions[i.val]! s = t)
    (observation : observed s instructions[i.val]! = event) :
    Step base s t event := by
  subst t event
  exact .caller i running pc (by rw [pc]; exact fetch loaded i) permit

def setupState (base : Addr) (s : State) (records : Events) (accepted index : Nat) : State :=
  if index = 0 then s else
  let r := s.writeReg64 .sp (frame s)
  let r := if 2 ≤ index then r.writeReg64 .x29 (frame s) else r
  let r := if 3 ≤ index then r.writeReg64 .x1 (BitVec.ofNat 64 accepted) else r
  let r := if 4 ≤ index then r.writeReg64 .x4 (BitVec.ofNat 64 (byteCount records)) else r
  let r := if 5 ≤ index then r.writeReg64 .x5 (partAddress s) else r
  let r := if 6 ≤ index then r.writeReg64 .x3 0 else r
  (r.setMem (savedMemory s)).setPC (site base index)

private theorem framePair (base : Addr) (s : State) (aligned : s.spAligned = true)
    (first : s.mem.canWrite (slot s 0) 8 = true)
    (second : s.mem.canWrite (slot s 8) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem (savedMemory s)).writeReg64 .sp (frame s)).advancePC := by
  change s.mem.canWrite (s.sp - 80 + 0) 8 = true at first
  change s.mem.canWrite (s.sp - 80 + 8) 8 = true at second
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, Memory.writeSized,
    savedMemory, slot, frame, BitVec.sub_eq_add_neg] at first second ⊢
  simp [first, second]

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write
attribute [local irreducible] savedMemory

private theorem setup_zero {base s records accepted} (e : Entry base s records accepted) :
    Step base s (setupState base s records accepted 1)
      (site base 0, [⟨slot s 0, 8, true⟩, ⟨slot s 8, 8, true⟩]) := by
  have first := e.writeStack 0 (by decide) (by decide)
  have second := e.writeStack 8 (by decide) (by decide)
  have aligned := (sp_alignment s).mpr e.stackAligned
  have position : s.pc = site base 0 := by simpa [site] using e.pc
  have observation : observed s instructions[0]! =
      (site base 0, [⟨slot s 0, 8, true⟩, ⟨slot s 8, 8, true⟩]) := by
    simp [observed, instructions, evalAddrMode, frame, BitVec.sub_eq_add_neg, slot, site, e.pc]
  apply wrapper_step 0 e.wrapper e.running position
  · refine ⟨?_, fun _ => aligned⟩
    intro access appears
    change access ∈ (observed s instructions[0]!).2 at appears
    rw [observation] at appears
    simp only [List.mem_cons, List.not_mem_nil, or_false] at appears
    rcases appears with rfl | rfl
    · exact first
    · exact second
  · change (program base).evalInst instructions[0]! s = _
    rw [framePair base s aligned first second]
    simp [setupState, site, e.pc]
  · exact observation

private theorem read_input {base s records accepted} (e : Entry base s records accepted) :
    (savedMemory s).read64 (inputAddress s) = BitVec.ofNat 64 accepted :=
  (saved_agree e.inputFrame).read64.trans e.inputValue

private theorem read_count {base s records accepted} (e : Entry base s records accepted) :
    (savedMemory s).read64 (countAddress s) = BitVec.ofNat 64 (byteCount records) := by
  exact ((saved_agree e.stateFrame).subspan (offset := 16) (size := 8) (by decide)).read64.trans e.countValue

private theorem setup_tail {base s records accepted} (e : Entry base s records accepted) :
    ∀ i : Fin 5, Step base (setupState base s records accepted (i.val + 1))
      (setupState base s records accepted (i.val + 2)) (setupTrace base s)[i.val + 1]! := by
  intro i
  have loadInput : (savedMemory s).canRead (inputAddress s) 8 = true :=
    (saved_agree e.inputFrame).canRead.trans e.inputReadable
  have loadCount : (savedMemory s).canRead (countAddress s) 8 = true :=
    ((saved_agree e.stateFrame).subspan (offset := 16) (size := 8) (by decide)).canRead.trans e.countReadable
  have inputWord := read_input e
  have countWord := read_count e
  simp [inputAddress, countAddress, stateAddress, Reg.x0, Reg.x1] at loadInput loadCount inputWord countWord
  let atIndex := fun index => setupState base s records accepted index
  have position (n : Nat) (positive : n ≠ 0) : (atIndex n).pc = site base n := by
    simp [atIndex, setupState, positive]
  have loaded (n : Nat) (positive : n ≠ 0) : HasImage base (atIndex n).mem := by
    simpa [atIndex, setupState, positive] using saved_wrapper e
  have live (n : Nat) (positive : n ≠ 0) : (atIndex n).status = .Running := by
    have write (t : State) (r : Reg) (v : Addr) : (t.writeReg64 r v).status = t.status := by cases r <;> rfl
    have choose (c : Prop) [Decidable c] (a b : State) :
        (if c then a else b).status = (if c then a.status else b.status) := by
      split <;> rfl
    have update (t : State) (m : Memory) (pc : Addr) :
        ((t.setMem m).setPC pc).status = t.status := rfl
    simp only [atIndex, setupState, positive, if_false, update, write, choose, ite_self, e.running]
  obtain ⟨i, small⟩ := i
  have each : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases each with rfl | rfl | rfl | rfl | rfl
  · apply wrapper_step 1 (loaded 1 (by decide)) (live 1 (by decide)) (position 1 (by decide))
    · change granted (atIndex 1) instructions[1]!
      simp [instructions, granted, observed]
    · change (program base).evalInst instructions[1]! (atIndex 1) = atIndex 2
      simp [atIndex, setupState, instructions, Program.evalInst, execInstWithSvc, execAddSubImm,
        State.readReg, State.writeReg, evalAddSub, AddWithCarry64, site]
      rw [BitVec.add_assoc]
      rfl
    · rfl
  · apply wrapper_step 2 (loaded 2 (by decide)) (live 2 (by decide)) (position 2 (by decide))
    · change granted (atIndex 2) instructions[2]!
      simp [atIndex, setupState, instructions, granted, observed, evalAddrMode, AddrMode.baseReg,
        loadInput, inputAddress, Reg.x1, Reg.x29]
    · change (program base).evalInst instructions[2]! (atIndex 2) = atIndex 3
      simp [atIndex, setupState, instructions, Program.evalInst, execInstWithSvc, execLdr,
        checkAddrSPAligned, evalAddrMode, State.readReg, State.writeReg, checkRegSPAligned, AddrMode.baseReg,
        Memory.readSized, loadInput, inputWord, inputAddress, Reg.x1, Reg.x29, site, BitVec.add_assoc]
    · change observed (atIndex 2) instructions[2]! = (site base 2, [⟨inputAddress s, 8, false⟩])
      simp [atIndex, observed, instructions, setupState, evalAddrMode, inputAddress, Reg.x1, Reg.x29]
  · apply wrapper_step 3 (loaded 3 (by decide)) (live 3 (by decide)) (position 3 (by decide))
    · change granted (atIndex 3) instructions[3]!
      simp [atIndex, setupState, instructions, granted, observed, evalAddrMode, AddrMode.baseReg,
        loadCount, countAddress, stateAddress, Reg.x0, Reg.x1, Reg.x4, Reg.x29]
    · change (program base).evalInst instructions[3]! (atIndex 3) = atIndex 4
      simp [atIndex, setupState, instructions, Program.evalInst, execInstWithSvc, execLdr,
        checkAddrSPAligned, evalAddrMode, State.readReg, State.writeReg, checkRegSPAligned, AddrMode.baseReg,
        Memory.readSized, loadCount, countWord, countAddress, stateAddress, Reg.x0, Reg.x1, Reg.x4,
        Reg.x29, site, BitVec.add_assoc]
    · change observed (atIndex 3) instructions[3]! = (site base 3, [⟨countAddress s, 8, false⟩])
      simp [atIndex, observed, instructions, setupState, evalAddrMode, countAddress, stateAddress,
        Reg.x0, Reg.x1, Reg.x29]
  · apply wrapper_step 4 (loaded 4 (by decide)) (live 4 (by decide)) (position 4 (by decide))
    · change granted (atIndex 4) instructions[4]!
      simp [instructions, granted, observed]
    · change (program base).evalInst instructions[4]! (atIndex 4) = atIndex 5
      simp [atIndex, setupState, instructions, Program.evalInst, execInstWithSvc, execAddSubImm,
        State.readReg, State.writeReg, evalAddSub, AddWithCarry64, Reg.x0, Reg.x4, Reg.x5, Reg.x29,
        partAddress, stateAddress, site]
      have literal : BitVec.setWidth 64 (24#65 + BitVec.setWidth 65 (s.regs.regs 0#5)) =
          s.regs.regs 0#5 + 24#64 := by
        rw [BitVec.setWidth_add _ _ (by decide)]
        simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
      rw [literal, BitVec.add_assoc]
      exact ⟨rfl, rfl⟩
    · rfl
  · apply wrapper_step 5 (loaded 5 (by decide)) (live 5 (by decide)) (position 5 (by decide))
    · change granted (atIndex 5) instructions[5]!
      simp [instructions, granted, observed]
    · change ((atIndex 5).writeReg64 .x3 0).advancePC = atIndex 6
      simp [atIndex, setupState, site, BitVec.add_assoc]
    · rfl

theorem setup_exec {base s records accepted} (e : Entry base s records accepted) :
    Retires base (setupTrace base s) s (setupState base s records accepted 6) := by
  exact .next (setup_zero e) (.next (setup_tail e 0) (.next (setup_tail e 1)
    (.next (setup_tail e 2) (.next (setup_tail e 3) (.next (setup_tail e 4) .done)))))

theorem setup_loopAt {base s records accepted} (e : Entry base s records accepted) :
    LoopAt base (setupState base s records accepted 6) (partAddress s) 0 accepted records := by
  refine ⟨saved_wrapper e, e.running, rfl, ?_, ?_, ?_, ?_,
    by simpa using e.valid.1, e.acceptedFits, saved_header e⟩ <;>
    simp [setupState, Reg.x1, Reg.x3, Reg.x4, Reg.x5, Reg.x29]

end Libp2p.QEvDrop.ARM64
