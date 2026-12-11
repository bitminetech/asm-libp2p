import Proofs.CopyARM64Frame

namespace Libp2p.Copy.ARM64

open Arm64

inductive DescriptorLoad : Site → Reg → Word → Prop where
  | count : DescriptorLoad 0 .x3 40
  | destination : DescriptorLoad 1 .x4 32
  | stateExtent : DescriptorLoad 2 .x7 16
  | source : DescriptorLoad 8 .x5 24
  | sourceExtent : DescriptorLoad 9 .x7 8
  | mode : DescriptorLoad 10 .x6 0
  | sameExtent : DescriptorLoad 21 .x7 16

set_option linter.unusedSimpArgs false in
theorem descriptorEffect {i : Site} {reg : Reg} {offset : Word}
    (load : DescriptorLoad i reg offset) (base : Word) (s : State)
    (allowed : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true) :
    (program base).evalInst instructions[i.val]! s =
      (s.writeReg64 reg (s.mem.read64 (s.readReg64 .x0 + offset))).advancePC := by
  have instruction : instructions[i.val]! = .ldr .W64 .X64 false reg (.Offset .x0 offset) := by
    cases load <;> rfl
  rw [instruction]
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, Memory.readSized, MemWidth.bytes,
    State.writeReg, allowed]

theorem descriptorStep {i : Site} {reg : Reg} {offset : Word} {base : Word} {s : State}
    (load : DescriptorLoad i reg offset) (image : ImageLoaded base s.mem)
    (live : s.status = .Running) (entry : s.pc = sitePC base i)
    (allowed : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true) :
    let address := s.readReg64 .x0 + offset
    let t := (s.writeReg64 reg (s.mem.read64 address)).advancePC
    Observed base [(sitePC base i, [⟨address, 8, false⟩])] s t ∧
      t.pc = sitePC base i + 4 ∧ t.mem = s.mem ∧ t.status = s.status := by
  have step := observe i image live entry
  rw [descriptorEffect load base s allowed, entry] at step
  have readAccess : accessAt s i = [⟨s.readReg64 .x0 + offset, 8, false⟩] := by
    cases load <;> rfl
  rw [readAccess] at step
  refine ⟨step, ?_, rfl, rfl⟩
  change s.pc + 4 = _
  rw [entry]

open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)

inductive LowerGuard : Site → Site → Site → Reg → Reg → Prop where
  | destinationOffset : LowerGuard 3 4 42 .x7 .x4
  | destinationCount : LowerGuard 6 7 42 .x7 .x3
  | overlap : LowerGuard 18 19 44 .x8 .x3
  | sourceOffset : LowerGuard 22 23 42 .x7 .x5
  | sourceCount : LowerGuard 25 26 42 .x7 .x3

theorem lowerGuard {test branch failure : Site} {left right : Reg}
    (guard : LowerGuard test branch failure left right) {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base test) :
    let flags := compareFlags (s.readReg64 left) (s.readReg64 right)
    let taken := (s.readReg64 left).toNat < (s.readReg64 right).toNat
    let t := (s.setPState flags).setPC (if taken then sitePC base failure else sitePC base branch + 4)
    Observed base [(sitePC base test, []), (sitePC base branch, [])] s t ∧
      t.mem = s.mem ∧ t.regs = s.regs ∧ t.status = s.status := by
  let flags := compareFlags (s.readReg64 left) (s.readReg64 right)
  let tested := (s.setPState flags).advancePC
  let taken := (s.readReg64 left).toNat < (s.readReg64 right).toNat
  have next : tested.pc = sitePC base branch := by
    change s.pc + 4 = _
    rw [entry]
    cases guard <;> simp only [sitePC, BitVec.add_assoc] <;> rfl
  have testEffect : (program base).evalInst instructions[test.val]! s = tested := by
    have instruction : instructions[test.val]! = .addSubShift .W64 .SUBS .xzr left right .LSL 0 := by
      cases guard <;> rfl
    rw [instruction]
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.setPState,
      compareFlags, tested, flags]
  have transfer : (program base).evalInst instructions[branch.val]! tested =
      if !flags.c then tested.setPC (sitePC base failure) else tested.advancePC := by
    have toFailure (offset : Word) (target : tested.pc + offset = sitePC base failure) :
        (program base).evalInst (.bCond .CC offset) tested =
          if !flags.c then tested.setPC (sitePC base failure) else tested.advancePC := by
      change (if !flags.c then tested.setPC (tested.pc + offset) else tested.advancePC) = _
      rw [target]
    cases guard <;> apply toFailure <;> rw [next] <;>
      simp only [sitePC, BitVec.add_assoc] <;> rfl
  have effect : (program base).evalInst instructions[branch.val]! tested =
      (s.setPState flags).setPC (if taken then sitePC base failure else sitePC base branch + 4) := by
    rw [transfer, show flags.c = decide ((s.readReg64 right).toNat ≤ (s.readReg64 left).toNat)
      from compare_carry _ _]
    by_cases low : taken
    · have denied : ¬ (s.readReg64 right).toNat ≤ (s.readReg64 left).toNat := by
        dsimp [taken] at low
        omega
      simp only [denied, decide_false, Bool.not_false, if_true, if_pos low]
      rfl
    · have accepted : (s.readReg64 right).toNat ≤ (s.readReg64 left).toNat := by
        dsimp [taken] at low
        omega
      simp only [accepted, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_neg low]
      change (s.setPState flags).setPC (tested.pc + 4) = _
      rw [next]
  have first := observe test image live entry
  have second := observe branch (show ImageLoaded base tested.mem from image)
    (show tested.status = .Running from live) next
  rw [testEffect, entry] at first
  rw [effect, next] at second
  have noTest : accessAt s test = [] := by cases guard <;> rfl
  have noBranch : accessAt tested branch = [] := by cases guard <;> rfl
  rw [noTest] at first
  rw [noBranch] at second
  exact ⟨first.trans second, rfl, rfl, rfl⟩

end Libp2p.Copy.ARM64
