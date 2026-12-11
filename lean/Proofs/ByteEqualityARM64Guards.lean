import Proofs.ByteEqualityARM64Steps
import Proofs.VarintLengthARM64

namespace Libp2p.ByteEquality.ARM64

open Arm64
open Libp2p.Copy.ARM64 (subtract)
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)

inductive PairSite : Site → Address → Prop where
  | left : PairSite 0 0
  | right : PairSite 8 16

set_option linter.unusedSimpArgs false in
theorem loadPair {site : Site} {offset : Address} (pair : PairSite site offset)
    (base : Address) (s : State)
    (first : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x0 + offset + 8#64) 8 = true) :
    (program base).evalInst instructions[site.val]! s =
      ((s.writeReg64 .x4 (s.mem.read64 (s.readReg64 .x0 + offset))).writeReg64 x5
        (s.mem.read64 (s.readReg64 .x0 + offset + 8#64))).advancePC := by
  have op : instructions[site.val]! = .ldp .W64 false .x4 x5 (.Offset .x0 offset) := by
    cases pair <;> rfl
  rw [op]
  simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.readSized, MemWidth.bytes, State.writeReg, first, second]

set_option linter.unusedSimpArgs false in
theorem loadCount (base : Address) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0 + 32#64) 8 = true) :
    (program base).evalInst instructions[4]! s =
      (s.writeReg64 x6 (s.mem.read64 (s.readReg64 .x0 + 32#64))).advancePC := by
  change (program base).evalInst (.ldr .W64 .X64 false x6 (.Offset .x0 32)) s = _
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.readSized, MemWidth.bytes, State.writeReg, grant]

inductive SubSite : Site → Prop where
  | left : SubSite 3
  | right : SubSite 11

set_option linter.unusedSimpArgs false in
theorem reduceExtent {site : Site} (kind : SubSite site) (base : Address) (s : State) :
    (program base).evalInst instructions[site.val]! s =
      (s.writeReg64 .x4 (s.readReg64 .x4 - s.readReg64 x5)).advancePC := by
  have op : instructions[site.val]! = .addSubShift .W64 .SUB .x4 .x4 x5 .LSL 0 := by
    cases kind <;> rfl
  rw [op]
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
    State.readReg, State.writeReg, subtract]

inductive AddSite : Site → Reg → Prop where
  | left : AddSite 7 .x1
  | right : AddSite 14 .x2

set_option linter.unusedSimpArgs false in
theorem offsetPointer {site : Site} {reg : Reg} (kind : AddSite site reg) (base : Address) (s : State) :
    (program base).evalInst instructions[site.val]! s =
      (s.writeReg64 reg (s.readReg64 reg + s.readReg64 x5)).advancePC := by
  have op : instructions[site.val]! = .addSubShift .W64 .ADD reg reg x5 .LSL 0 := by
    cases kind <;> rfl
  rw [op]
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
    State.readReg, State.writeReg, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

inductive Guard : Site → Site → Reg → Address → Prop where
  | leftOffset : Guard 1 2 x5 128
  | leftCount : Guard 5 6 x6 112
  | rightOffset : Guard 9 10 x5 96
  | rightCount : Guard 12 13 x6 84

theorem guardEffects {cmp branch : Site} {rhs : Reg} {disp : Address}
    (kind : Guard cmp branch rhs disp) (base : Address) (s : State) :
    let tested := (s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 rhs))).advancePC
    (program base).evalInst instructions[cmp.val]! s = tested ∧
    (program base).evalInst instructions[branch.val]! tested =
      if (s.readReg64 .x4).toNat < (s.readReg64 rhs).toNat then
        tested.setPC (tested.pc + disp) else tested.advancePC := by
  dsimp only
  constructor
  · have instruction : instructions[cmp.val]! = .addSubShift .W64 .SUBS .xzr .x4 rhs .LSL 0 := by
      cases kind <;> rfl
    rw [instruction]
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
      State.readReg, State.writeReg, State.writeReg64, State.setPState, compareFlags]
  · have carry := compare_carry (s.readReg64 .x4) (s.readReg64 rhs)
    have branchEffect : (program base).evalInst instructions[branch.val]!
        ((s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 rhs))).advancePC) =
        if !(compareFlags (s.readReg64 .x4) (s.readReg64 rhs)).c then
          ((s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 rhs))).advancePC).setPC
            (((s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 rhs))).advancePC).pc + disp)
        else ((s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 rhs))).advancePC).advancePC := by
      cases kind <;> rfl
    rw [branchEffect, carry]
    by_cases h : (s.readReg64 .x4).toNat < (s.readReg64 rhs).toNat
    · simp [h, show ¬(s.readReg64 rhs).toNat ≤ (s.readReg64 .x4).toNat by omega]
    · simp [h, show (s.readReg64 rhs).toNat ≤ (s.readReg64 .x4).toNat by omega]

set_option linter.unusedSimpArgs false in
theorem runGuard {cmp branch : Site} {rhs : Reg} {disp : Address}
    (kind : Guard cmp branch rhs disp) {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base cmp) :
    let t := (s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 rhs))).setPC
      (if (s.readReg64 .x4).toNat < (s.readReg64 rhs).toNat then pcAt base 34 else pcAt base (branch + 1))
    Run base [cmp, branch] [(pcAt base cmp, []), (pcAt base branch, [])] s t := by
  let tested := (s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 rhs))).advancePC
  have first : Run base [cmp] [(s.pc, accessAt s cmp)] s tested := single cmp image live pc (by
    simpa only [getElem!_pos instructions cmp.val cmp.isLt] using (guardEffects kind base s).1)
  have atBranch : tested.pc = pcAt base branch := by
    change s.pc + 4 = _
    rw [pc]
    cases kind <;> simp only [pcAt, BitVec.add_assoc] <;> rfl
  have a : accessAt s cmp = [] := by cases kind <;> rfl
  have b : accessAt tested branch = [] := by cases kind <;> rfl
  dsimp only
  have effect := (guardEffects kind base s).2
  rw [getElem!_pos instructions branch.val branch.isLt] at effect
  have second := single (s := tested) branch image live atBranch effect
  rw [pc, a] at first
  have exactPc : (if (s.readReg64 .x4).toNat < (s.readReg64 rhs).toNat then
        tested.setPC (tested.pc + disp) else tested.advancePC) =
      (s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 rhs))).setPC
        (if (s.readReg64 .x4).toNat < (s.readReg64 rhs).toNat then pcAt base 34 else pcAt base (branch + 1)) := by
    split <;> rename_i h <;> try simp only [h, if_true, if_false]
    · change tested.setPC (tested.pc + disp) = tested.setPC (pcAt base 34)
      rw [atBranch]
      cases kind <;> simp only [pcAt, BitVec.add_assoc] <;> rfl
    · change tested.setPC (tested.pc + 4) = tested.setPC (pcAt base (branch + 1))
      rw [atBranch]
      cases kind <;> simp only [pcAt, BitVec.add_assoc] <;> rfl
  change Run base [branch] _ tested (if _ then tested.setPC (tested.pc + disp) else tested.advancePC) at second
  rw [exactPc, b] at second
  simpa only [atBranch] using first.trans second

end Libp2p.ByteEquality.ARM64
