import Models.ZeroARM64
import Proofs.Zero
import Proofs.CopyARM64Steps

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.Copy.ARM64 (subtract)

theorem Run.trans {base : BitVec 64} {a b c : State} {xs ys : List (Site)}
    (ab : Run base xs a b) (bc : Run base ys b c) : Run base (xs ++ ys) a c := by
  induction ab with
  | done => exact bc
  | step one _ ih => exact .step one (ih bc)

theorem Run.first_return {base stop : BitVec 64} {s final : State} {trace}
    (steps : Run base trace s final)
    (outside : ∀ i : Site, stop ≠ pcAt base i) :
    StepsUntil (program base) (fun t => t.pc = stop) s final := by
  induction steps with
  | done => exact .refl _
  | @step index _ _ _ _ one _ ih =>
    cases one with
    | exec pc running fetched =>
      exact .step (by simpa [pc] using Ne.symm (outside index)) (.exec running fetched) ih

theorem fetch_instruction {base : BitVec 64} {memory : Arm64.Memory}
    (loaded : ImageLoaded base memory) (i : Site) :
    (program base).fetchMem memory (pcAt base i) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decode
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word,
    ne_eq, not_true_eq_false]
  rw [getElem!_pos words i.val i.isLt]
  exact decodes

theorem step_instruction {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (i : Site) (pc : s.pc = pcAt base i) :
    StepAt base i s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply StepAt.exec pc running
  rw [pc]
  exact fetch_instruction loaded i

theorem storeWord (base : Address) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    (program base).evalInst instructions[13]! s =
      (s.setMem (s.mem.write64 (s.readReg64 .x1) 0)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
    Memory.writeSized, grant]
  rfl

theorem storeByte (base : Address) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x1) 1 = true) :
    (program base).evalInst instructions[18]! s =
      (s.setMem (s.mem.write8 (s.readReg64 .x1) 0)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
    Memory.writeSized, grant]
  rfl

theorem load_extent (base : Address) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst instructions[0]! s =
      (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
    Memory.readSized, State.writeReg, grant]

theorem load_offset (base : Address) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true) :
    (program base).evalInst instructions[1]! s =
      (s.writeReg64 .x3 (s.mem.read64 (s.readReg64 .x0 + 8#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
    Memory.readSized, State.writeReg, grant]

theorem load_count (base : Address) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true) :
    (program base).evalInst instructions[5]! s =
      (s.writeReg64 .x4 (s.mem.read64 (s.readReg64 .x0 + 16#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
    Memory.readSized, State.writeReg, grant]

theorem subWord (base : Address) (s : State) :
    (program base).evalInst instructions[15]! s =
      (s.writeReg64 .x4 (s.readReg64 .x4 - 8#64)).advancePC := by
  change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x4) (~~~(8#64)) true).1).advancePC = _
  rw [subtract]

theorem subByte (base : Address) (s : State) :
    (program base).evalInst instructions[20]! s =
      (s.writeReg64 .x4 (s.readReg64 .x4 - 1#64)).advancePC := by
  change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x4) (~~~(1#64)) true).1).advancePC = _
  rw [subtract]

open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)

theorem wordGuard (base : Address) (s : State) :
    let tested := (program base).evalInst instructions[11]! s
    (program base).evalInst instructions[12]! tested =
      if (s.readReg64 .x4).toNat < 8 then tested.setPC (s.pc + 24#64) else tested.advancePC := by
  let tested := (s.setPState (compareFlags (s.readReg64 .x4) 8)).advancePC
  change (if !tested.pstate.c then tested.setPC (tested.pc + 20) else tested.advancePC) =
    if (s.readReg64 .x4).toNat < 8 then tested.setPC (s.pc + 24#64) else tested.advancePC
  have carry : tested.pstate.c = decide (8 ≤ (s.readReg64 .x4).toNat) :=
    compare_carry _ _
  rw [carry]
  by_cases low : (s.readReg64 .x4).toNat < 8
  · simp [low, show ¬8 ≤ (s.readReg64 .x4).toNat by omega, tested, State.advancePC,
      State.setPState, State.setPC, BitVec.add_assoc]
  · simp [low, show 8 ≤ (s.readReg64 .x4).toNat by omega]

theorem byteGuard (base : Address) (s : State) :
    (program base).evalInst instructions[17]! s =
      if s.readReg64 .x4 = 0#64 then s.setPC (s.pc + 20#64) else s.advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, State.readReg]

inductive ValidationCompare : Site → Site → Reg → Address → Prop where
  | extent : ValidationCompare 2 3 .x3 84
  | count : ValidationCompare 6 7 .x4 68

theorem validationCompare {cmp branch : Site} {rhs : Reg} {disp : Address}
    (kind : ValidationCompare cmp branch rhs disp) (base : Address) (s : State) :
    let tested := (s.setPState (compareFlags (s.readReg64 .x2) (s.readReg64 rhs))).advancePC
    (program base).evalInst instructions[cmp.val]! s = tested ∧
    (program base).evalInst instructions[branch.val]! tested =
      if (s.readReg64 .x2).toNat < (s.readReg64 rhs).toNat then
        tested.setPC (tested.pc + disp) else tested.advancePC := by
  dsimp only
  constructor
  · have instruction : instructions[cmp.val]! = .addSubShift .W64 .SUBS .xzr .x2 rhs .LSL 0 := by
      cases kind <;> rfl
    rw [instruction]
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
      State.readReg, State.writeReg, State.writeReg64, State.setPState, compareFlags]
  · have carry := compare_carry (s.readReg64 .x2) (s.readReg64 rhs)
    have branchEffect : (program base).evalInst instructions[branch.val]!
        ((s.setPState (compareFlags (s.readReg64 .x2) (s.readReg64 rhs))).advancePC) =
        if !(compareFlags (s.readReg64 .x2) (s.readReg64 rhs)).c then
          ((s.setPState (compareFlags (s.readReg64 .x2) (s.readReg64 rhs))).advancePC).setPC
            (((s.setPState (compareFlags (s.readReg64 .x2) (s.readReg64 rhs))).advancePC).pc + disp)
        else ((s.setPState (compareFlags (s.readReg64 .x2) (s.readReg64 rhs))).advancePC).advancePC := by
      cases kind <;> rfl
    rw [branchEffect, carry]
    by_cases h : (s.readReg64 .x2).toNat < (s.readReg64 rhs).toNat
    · simp [h, show ¬(s.readReg64 rhs).toNat ≤ (s.readReg64 .x2).toNat by omega]
    · simp [h, show (s.readReg64 rhs).toNat ≤ (s.readReg64 .x2).toNat by omega]

end Libp2p.Zero.ARM64
