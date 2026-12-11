import Proofs.ByteEqualityARM64Setup
import Proofs.ByteEqualityARM64Loop
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.ByteEquality.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags write64_outside)

theorem retainImage {base address : Address} {m : Arm64.Memory} (word : Address)
    (loaded : ImageLoaded base m) (separate : OutputSeparated base address) :
    ImageLoaded base (m.write64 address word) := by
  intro site
  let pc := pcAt base site
  obtain ⟨aligned, executable, known⟩ := loaded site
  change m.canExec pc 4 = true at executable
  change m.read32 pc = words[site.val]! at known
  have cell (j : Fin 4) :=
    write64_outside m address (pc + BitVec.ofNat 64 j.val) word
      (fun i => separate site j i.val i.isLt)
  have h0 : (m.write64 address word).cells (pc + 0#64) = m.cells (pc + 0#64) := cell 0
  have h1 : (m.write64 address word).cells (pc + 1#64) = m.cells (pc + 1#64) := cell 1
  have h2 : (m.write64 address word).cells (pc + 2#64) = m.cells (pc + 2#64) := cell 2
  have h3 : (m.write64 address word).cells (pc + 3#64) = m.cells (pc + 3#64) := cell 3
  simp only [BitVec.add_zero] at h0
  refine ⟨aligned, ?_, ?_⟩
  · change (m.write64 address word).canExec pc 4 = true
    simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3]
      using executable
  · change (m.write64 address word).read32 pc = _
    simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using known

set_option linter.unusedSimpArgs false in
theorem compareZero (base : Address) (s : State) :
    (program base).evalInst instructions[25]! s =
      (s.setPState (compareFlags (s.readReg64 x7) 0#64)).advancePC := by
  change (program base).evalInst (.addSubImm .W64 .SUBS .xzr x7 0 false) s = _
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.writeReg64, State.setPState, compareFlags]

theorem compareZeroFlag (a : Address) : (compareFlags a 0#64).z = (a == 0#64) := by
  change (AddWithCarry64 a (~~~(0#64)) true).2.z = _
  have result := Libp2p.Copy.ARM64.subtract a (0#64)
  change ((AddWithCarry64 a (~~~(0#64)) true).1 == 0#64) = _
  rw [result, BitVec.sub_zero]

set_option linter.unusedSimpArgs false in
theorem selectBit (base : Address) (s : State) (value : Address)
    (flags : s.pstate = compareFlags value 0#64) :
    (program base).evalInst instructions[26]! s =
      (s.writeReg64 x7 (if value = 0#64 then 1 else 0)).advancePC := by
  change (program base).evalInst (.condSelect .W64 .CSINC x7 .xzr .xzr .NE) s = _
  simp [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds, flags,
    compareZeroFlag, State.readReg, State.readReg64, State.writeReg]

set_option linter.unusedSimpArgs false in
theorem storeBit (base : Address) (s : State) (grant : s.mem.canWrite (s.readReg64 .x3) 8 = true) :
    (program base).evalInst instructions[27]! s =
      (s.setMem (s.mem.write64 (s.readReg64 .x3) (s.readReg64 x7))).advancePC := by
  change (program base).evalInst (.str .X64 x7 (.Offset .x3 0)) s = _
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
    evalAddrMode, Memory.writeSized, grant]

theorem clearFlags (base : Address) (s : State) :
    (program base).evalInst instructions[31]! s =
      (s.setPState (compareFlags 0 0)).advancePC := rfl

theorem reject {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base 34) :
    let t := (s.writeReg64 .x0 1).setPC (s.readReg64 .lr)
    Run base rejectSites (rejectEvents base) s t := by
  let u := (s.writeReg64 .x0 1).advancePC
  have atReturn : u.pc = pcAt base 35 := by
    change s.pc + 4 = _
    rw [pc]; simp only [pcAt, BitVec.add_assoc]; rfl
  have first := single 34 image live pc (show (program base).evalInst instructions[34]! s = u by rfl)
  have second := single 35 (s := u) image live atReturn
    (show (program base).evalInst instructions[35]! u = (s.writeReg64 .x0 1).setPC (s.readReg64 .lr) by rfl)
  rw [pc] at first
  rw [atReturn] at second
  exact first.trans second

set_option maxHeartbeats 1000000 in
theorem succeed {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base 18)
    (empty : s.readReg64 x6 = 0#64) (grant : s.mem.canWrite (s.readReg64 .x3) 8 = true)
    (separate : OutputSeparated base (s.readReg64 .x3)) :
    ∃ t, Run base successSites (successEvents base (s.readReg64 .x3)) s t ∧
      t.mem = s.mem.write64 (s.readReg64 .x3) (if s.readReg64 x7 = 0#64 then 1 else 0) ∧
      t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.readReg64 .x0 = 0#64 ∧
      t.readReg64 x7 = 0#64 ∧ t.readReg64 x8 = 0#64 ∧ t.readReg64 x9 = 0#64 ∧
      t.pstate = compareFlags 0 0 := by
  let a := s.setPC (pcAt base 25)
  have one : Run base [18] [(pcAt base 18, [])] s a := by
    have effect : (program base).evalInst instructions[18]! s = a := by
      change (if s.readReg64 x6 == 0#64 then s.setPC (s.pc + 28) else s.advancePC) = _
      simp only [empty, BEq.rfl, if_true]
      change s.setPC (s.pc + 28) = s.setPC (pcAt base 25)
      rw [pc]
      simp only [pcAt, BitVec.add_assoc]; rfl
    have step := single 18 image live pc effect
    rw [pc] at step
    exact step
  let b := (a.setPState (compareFlags (s.readReg64 x7) 0#64)).advancePC
  have pcB : b.pc = pcAt base 26 := by
    change pcAt base 25 + 4 = _
    simp only [pcAt, BitVec.add_assoc]; rfl
  have two : Run base [25] [(pcAt base 25, [])] a b := single 25 (s := a) image live rfl (compareZero base a)
  let bit : Address := if s.readReg64 x7 = 0#64 then 1 else 0
  let c := (b.writeReg64 x7 bit).advancePC
  have three : Run base [26] [(pcAt base 26, [])] b c := by
    have step := single 26 (s := b) image live pcB (selectBit base b (s.readReg64 x7) rfl)
    rw [pcB] at step
    exact step
  have pcC : c.pc = pcAt base 27 := by
    change b.pc + 4 = _
    rw [pcB]; simp only [pcAt, BitVec.add_assoc]; rfl
  let d := (c.setMem (s.mem.write64 (s.readReg64 .x3) bit)).advancePC
  have four : Run base [27] [(pcAt base 27, [⟨s.readReg64 .x3, 8, true⟩])] c d := by
    have step := single 27 (s := c) image live pcC (storeBit base c grant)
    have access : accessAt c 27 = [⟨s.readReg64 .x3, 8, true⟩] := by
      change [(⟨s.readReg64 .x3 + 0#64, 8, true⟩ : DataAccess)] = _
      rw [BitVec.add_zero]
    rw [pcC, access] at step
    exact step
  have nextImage : ImageLoaded base d.mem := retainImage bit image separate
  have pcD : d.pc = pcAt base 28 := by
    change c.pc + 4 = _
    rw [pcC]; simp only [pcAt, BitVec.add_assoc]; rfl
  let e := (d.writeReg64 x7 0).advancePC
  have five : Run base [28] [(pcAt base 28, [])] d e := by
    have step := single 28 (s := d) nextImage live pcD (clearReg .finalAccumulator base d)
    rw [pcD] at step
    exact step
  have pcE : e.pc = pcAt base 29 := by
    change d.pc + 4 = _
    rw [pcD]; simp only [pcAt, BitVec.add_assoc]; rfl
  let f := (e.writeReg64 x8 0).advancePC
  have six : Run base [29] [(pcAt base 29, [])] e f := by
    have step := single 29 (s := e) nextImage live pcE (clearReg .finalLeft base e)
    rw [pcE] at step
    exact step
  have pcF : f.pc = pcAt base 30 := by
    change e.pc + 4 = _
    rw [pcE]; simp only [pcAt, BitVec.add_assoc]; rfl
  let g := (f.writeReg64 x9 0).advancePC
  have seven : Run base [30] [(pcAt base 30, [])] f g := by
    have step := single 30 (s := f) nextImage live pcF (clearReg .finalRight base f)
    rw [pcF] at step
    exact step
  have pcG : g.pc = pcAt base 31 := by
    change f.pc + 4 = _
    rw [pcF]; simp only [pcAt, BitVec.add_assoc]; rfl
  let h := (g.setPState (compareFlags 0 0)).advancePC
  have eight : Run base [31] [(pcAt base 31, [])] g h := by
    have step := single 31 (s := g) nextImage live pcG (clearFlags base g)
    rw [pcG] at step
    exact step
  have pcH : h.pc = pcAt base 32 := by
    change g.pc + 4 = _
    rw [pcG]; simp only [pcAt, BitVec.add_assoc]; rfl
  let i := (h.writeReg64 .x0 0).advancePC
  have nine : Run base [32] [(pcAt base 32, [])] h i := by
    have step := single 32 (s := h) nextImage live pcH (clearReg .status base h)
    rw [pcH] at step
    exact step
  have pcI : i.pc = pcAt base 33 := by
    change h.pc + 4 = _
    rw [pcH]; simp only [pcAt, BitVec.add_assoc]; rfl
  let t := i.setPC (s.readReg64 .lr)
  have ten : Run base [33] [(pcAt base 33, [])] i t := by
    have step := single 33 (s := i) nextImage live pcI
      (show (program base).evalInst instructions[33]! i = t by rfl)
    rw [pcI] at step
    exact step
  exact ⟨t, one.trans (two.trans (three.trans (four.trans (five.trans (six.trans
    (seven.trans (eight.trans (nine.trans ten)))))))), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Libp2p.ByteEquality.ARM64
