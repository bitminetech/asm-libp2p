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

inductive RegisterStep : Site → Reg → (State → Word) → Prop where
  | destinationRemaining : RegisterStep 5 .x7 fun s => s.readReg64 .x7 - s.readReg64 .x4
  | gap : RegisterStep 17 .x8 fun s => s.readReg64 .x4 - s.readReg64 .x5
  | within : RegisterStep 20 .x1 fun s => s.readReg64 .x2
  | sourceRemaining : RegisterStep 24 .x7 fun s => s.readReg64 .x7 - s.readReg64 .x5
  | sourceAddress : RegisterStep 27 .x1 fun s => s.readReg64 .x1 + s.readReg64 .x5
  | destinationAddress : RegisterStep 28 .x2 fun s => s.readReg64 .x2 + s.readReg64 .x4

theorem registerEffect {i : Site} {reg : Reg} {value : State → Word}
    (op : RegisterStep i reg value) (base : Word) (s : State) :
    (program base).evalInst instructions[i.val]! s = (s.writeReg64 reg (value s)).advancePC := by
  have subEffect (dst left right : Reg) :
      (program base).evalInst (.addSubShift .W64 .SUB dst left right .LSL 0) s =
        (s.writeReg64 dst (s.readReg64 left - s.readReg64 right)).advancePC := by
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64,
      evalAddSub, State.readReg, State.writeReg, subtract]
  have addEffect (dst left right : Reg) :
      (program base).evalInst (.addSubShift .W64 .ADD dst left right .LSL 0) s =
        (s.writeReg64 dst (s.readReg64 left + s.readReg64 right)).advancePC := by
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64,
      evalAddSub, State.readReg, State.writeReg, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  cases op
  case destinationRemaining => exact subEffect .x7 .x7 .x4
  case gap => exact subEffect .x8 .x4 .x5
  case within =>
    change (program base).evalInst (.logicalShift .W64 .ORR .x1 .xzr .x2 .LSL 0) s = _
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.readReg64, RegFile.read, State.writeReg]
  case sourceRemaining => exact subEffect .x7 .x7 .x5
  case sourceAddress => exact addEffect .x1 .x1 .x5
  case destinationAddress => exact addEffect .x2 .x2 .x4

theorem registerStep {i : Site} {reg : Reg} {value : State → Word}
    (op : RegisterStep i reg value) {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (entry : s.pc = sitePC base i) :
    let t := (s.writeReg64 reg (value s)).advancePC
    Observed base [(sitePC base i, [])] s t ∧
      t.pc = sitePC base i + 4 ∧ t.mem = s.mem ∧ t.status = s.status := by
  have step := observe i image live entry
  rw [registerEffect op base s, entry] at step
  have noAccess : accessAt s i = [] := by cases op <;> rfl
  rw [noAccess] at step
  refine ⟨step, ?_, rfl, rfl⟩
  change s.pc + 4 = _
  rw [entry]

inductive ZeroGuard : Site → Site → Reg → Bool → Prop where
  | disjointMode : ZeroGuard 11 22 .x6 false
  | withinExtent : ZeroGuard 14 44 .x7 true

theorem zeroGuard {i target : Site} {reg : Reg} {nonzero : Bool}
    (guard : ZeroGuard i target reg nonzero) {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (entry : s.pc = sitePC base i) :
    let taken := (s.readReg64 reg == 0#64) != nonzero
    let t := s.setPC (if taken then sitePC base target else sitePC base i + 4)
    Observed base [(sitePC base i, [])] s t ∧
      t.mem = s.mem ∧ t.regs = s.regs ∧ t.status = s.status := by
  have effect : (program base).evalInst instructions[i.val]! s =
      s.setPC (if (s.readReg64 reg == 0#64) != nonzero then sitePC base target else sitePC base i + 4) := by
    have resolve (d : Word) (jump : s.pc + d = sitePC base target)
        (op : instructions[i.val]! = .cbz .W64 nonzero reg d) :
        (program base).evalInst instructions[i.val]! s =
          s.setPC (if (s.readReg64 reg == 0#64) != nonzero then sitePC base target else sitePC base i + 4) := by
      rw [op]
      cases nonzero <;> by_cases zero : s.readReg64 reg = 0#64 <;>
        simp [Program.evalInst, execInstWithSvc, State.readReg, State.advancePC,
          State.setPC, jump, zero] <;> exact entry
    cases guard
    · exact resolve 44 (by rw [entry]; simp only [sitePC, BitVec.add_assoc]; rfl) rfl
    · exact resolve 120 (by rw [entry]; simp only [sitePC, BitVec.add_assoc]; rfl) rfl
  have step := observe i image live entry
  rw [effect, entry] at step
  have noAccess : accessAt s i = [] := by cases guard <;> rfl
  rw [noAccess] at step
  exact ⟨step, rfl, rfl, rfl⟩

theorem compare_zero (left right : Word) : (compareFlags left right).z = (left == right) := by
  change ((AddWithCarry64 left (~~~right) true).1 == 0#64) = (left == right)
  rw [subtract]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

inductive ModeGuard : Site → Site → Site → (State → Word) → (State → Word) → Bool → Prop where
  | mode : ModeGuard 12 13 44 (fun s => s.readReg64 .x6) (fun _ => 1) false
  | ordered : ModeGuard 15 16 20 (fun s => s.readReg64 .x4) (fun s => s.readReg64 .x5) true

theorem modeGuard {test branch target : Site} {left right : State → Word} {order : Bool}
    (guard : ModeGuard test branch target left right order) {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base test) :
    let tested := (s.setPState (compareFlags (left s) (right s))).advancePC
    let taken := if order then (left s).toNat ≤ (right s).toNat else left s ≠ right s
    let t := tested.setPC (if taken then sitePC base target else sitePC base branch + 4)
    Observed base [(sitePC base test, []), (sitePC base branch, [])] s t ∧
      t.mem = s.mem ∧ t.regs = s.regs ∧ t.status = s.status := by
  let flags := compareFlags (left s) (right s)
  let tested := (s.setPState flags).advancePC
  have next : tested.pc = sitePC base branch := by
    change s.pc + 4 = _
    rw [entry]
    cases guard <;> simp only [sitePC, BitVec.add_assoc] <;> rfl
  have testEffect : (program base).evalInst instructions[test.val]! s = tested := by
    cases guard
    · rfl
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0) s = tested
      simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64,
        evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.setPState,
        compareFlags, tested, flags]
  have effect : (program base).evalInst instructions[branch.val]! tested =
      tested.setPC (if (if order then (left s).toNat ≤ (right s).toNat else left s ≠ right s)
        then sitePC base target else sitePC base branch + 4) := by
    have fall : tested.advancePC = tested.setPC (sitePC base branch + 4) := by
      change tested.setPC (tested.pc + 4) = _
      rw [next]
    cases guard
    case mode =>
      change (if !flags.z then tested.setPC (tested.pc + 124) else tested.advancePC) = _
      have jump : tested.pc + 124 = sitePC base 44 := by
        rw [next]
        simp only [sitePC, BitVec.add_assoc]
        rfl
      change (if !flags.z then _ else _) =
        tested.setPC (if s.readReg64 .x6 ≠ 1 then sitePC base 44 else sitePC base 13 + 4)
      simp only [flags, compare_zero, jump, fall]
      by_cases eq : s.readReg64 .x6 = 1#64 <;> simp [eq]
    case ordered =>
      change (if !(flags.c && !flags.z) then tested.setPC (tested.pc + 16) else tested.advancePC) = _
      have jump : tested.pc + 16 = sitePC base 20 := by
        rw [next]
        simp only [sitePC, BitVec.add_assoc]
        rfl
      change (if !(flags.c && !flags.z) then _ else _) =
        tested.setPC (if (s.readReg64 .x4).toNat ≤ (s.readReg64 .x5).toNat
          then sitePC base 20 else sitePC base 16 + 4)
      simp only [flags, compare_carry, compare_zero, jump, fall]
      rcases Nat.lt_trichotomy (s.readReg64 .x4).toNat (s.readReg64 .x5).toNat with lt | eq | gt
      · simp [Nat.le_of_lt lt, Nat.not_le_of_gt lt]
      · simp [show s.readReg64 .x4 = s.readReg64 .x5 from BitVec.eq_of_toNat_eq eq]
      · have ne : s.readReg64 .x4 ≠ s.readReg64 .x5 := by
          intro equal
          rw [equal] at gt
          omega
        simp [Nat.le_of_lt gt, Nat.not_le_of_gt gt, ne]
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
