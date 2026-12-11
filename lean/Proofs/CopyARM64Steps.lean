import Models.CopyARM64
import Proofs.Copy
import Proofs.VarintLengthARM64

namespace Libp2p.Copy.ARM64

open Arm64

set_option linter.unusedSimpArgs false in
theorem loadWord (base : Word) (s : State) (grant : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    (program base).evalInst instructions[31]! s =
      ((s.writeReg64 .x1 (s.readReg64 .x1 + 8)).writeReg64 .x4
        (s.mem.read64 (s.readReg64 .x1))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.readSized, MemWidth.bytes,
    State.writeReg, grant]

set_option linter.unusedSimpArgs false in
theorem storeWord (base : Word) (s : State) (grant : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    (program base).evalInst instructions[32]! s =
      ((s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x4))).writeReg64 .x2
        (s.readReg64 .x2 + 8)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.writeSized, MemWidth.bytes, grant]

set_option linter.unusedSimpArgs false in
theorem loadByte (base : Word) (s : State) (grant : s.mem.canRead (s.readReg64 .x1) 1 = true) :
    (program base).evalInst instructions[36]! s =
      ((s.writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg64 .x4
        ((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.readSized, MemWidth.bytes,
    State.writeReg, grant]

set_option linter.unusedSimpArgs false in
theorem storeByte (base : Word) (s : State) (grant : s.mem.canWrite (s.readReg64 .x2) 1 = true) :
    (program base).evalInst instructions[37]! s =
      ((s.setMem (s.mem.write8 (s.readReg64 .x2) ((s.readReg64 .x4).truncate 8))).writeReg64 .x2
        (s.readReg64 .x2 + 1)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.writeSized, MemWidth.bytes, grant]

theorem copyWord (base : Word) (s : State)
    (canRead : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (canWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    let t := (program base).evalInst instructions[32]!
      ((program base).evalInst instructions[31]! s)
    t.mem = s.mem.write64 (s.readReg64 .x2) (s.mem.read64 (s.readReg64 .x1)) ∧
    t.pc = s.pc + 8 ∧ t.status = s.status ∧
    t.readReg64 .x1 = s.readReg64 .x1 + 8 ∧
    t.readReg64 .x2 = s.readReg64 .x2 + 8 ∧
    t.readReg64 .x3 = s.readReg64 .x3 := by
  let loaded := ((s.writeReg64 .x1 (s.readReg64 .x1 + 8)).writeReg64 .x4 (s.mem.read64 (s.readReg64 .x1))).advancePC
  have grant : loaded.mem.canWrite (loaded.readReg64 .x2) 8 = true := by
    change s.mem.canWrite (s.readReg64 .x2) 8 = true
    exact canWrite
  dsimp only
  rw [loadWord base s canRead]
  change (_ : State).mem = _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [storeWord base loaded grant]
  simp [loaded, State.advancePC, State.writeReg64, State.setMem, State.readReg64,
    RegFile.read, RegFile.write, BitVec.add_assoc]

theorem copyByte (base : Word) (s : State)
    (canRead : s.mem.canRead (s.readReg64 .x1) 1 = true)
    (canWrite : s.mem.canWrite (s.readReg64 .x2) 1 = true) :
    let t := (program base).evalInst instructions[37]!
      ((program base).evalInst instructions[36]! s)
    t.mem = s.mem.write8 (s.readReg64 .x2) (s.mem.read8 (s.readReg64 .x1)) ∧
    t.pc = s.pc + 8 ∧ t.status = s.status ∧
    t.readReg64 .x1 = s.readReg64 .x1 + 1 ∧
    t.readReg64 .x2 = s.readReg64 .x2 + 1 ∧
    t.readReg64 .x3 = s.readReg64 .x3 := by
  let loaded := ((s.writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg64 .x4 ((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC
  have grant : loaded.mem.canWrite (loaded.readReg64 .x2) 1 = true := by
    change s.mem.canWrite (s.readReg64 .x2) 1 = true
    exact canWrite
  dsimp only
  rw [loadByte base s canRead]
  change (_ : State).mem = _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [storeByte base loaded grant]
  simp [loaded, State.advancePC, State.writeReg64, State.setMem, State.readReg64,
    RegFile.read, RegFile.write, BitVec.add_assoc]

theorem Run.trans {p : Program} {base : BitVec 64} {a b c : State} {xs ys : List (Fin 46)}
    (ab : Run p base xs a b) (bc : Run p base ys b c) : Run p base (xs ++ ys) a c := by
  induction ab with
  | refl => exact bc
  | step one _ ih => exact .step one (ih bc)

theorem Run.first_return {p : Program} {base stop : BitVec 64} {s final : State} {trace}
    (steps : Run p base trace s final)
    (outside : ∀ i : Fin 46, stop ≠ base + BitVec.ofNat 64 (4 * i.val)) :
    StepsUntil p (fun t => t.pc = stop) s final := by
  induction steps with
  | refl => exact .refl _
  | @step index _ _ _ _ one _ ih =>
    cases one with
    | exec pc running fetched =>
      exact .step (by simpa [pc] using Ne.symm (outside index)) (.exec running fetched) ih

theorem fetch_instruction {base : BitVec 64} {memory : Arm64.Memory}
    (loaded : ImageLoaded base memory) (i : Fin 46) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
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
    (i : Fin 46) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    StepAt (program base) base i s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply StepAt.exec pc running
  rw [pc]
  exact fetch_instruction loaded i

open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)

theorem wordGuard (base : Word) (s : State) :
    let tested := (program base).evalInst instructions[29]! s
    (program base).evalInst instructions[30]! tested =
      if (s.readReg64 .x3).toNat < 8 then tested.setPC (s.pc + 24) else tested.advancePC := by
  let tested := (s.setPState (compareFlags (s.readReg64 .x3) 8)).advancePC
  change (if !tested.pstate.c then tested.setPC (tested.pc + 20) else tested.advancePC) =
    if (s.readReg64 .x3).toNat < 8 then tested.setPC (s.pc + 24) else tested.advancePC
  have carry : tested.pstate.c = decide (8 ≤ (s.readReg64 .x3).toNat) := by
    exact compare_carry _ _
  rw [carry]
  by_cases low : (s.readReg64 .x3).toNat < 8
  · simp [low, show ¬8 ≤ (s.readReg64 .x3).toNat by omega, tested, State.advancePC,
      State.setPState, State.setPC, BitVec.add_assoc]
  · simp [low, show 8 ≤ (s.readReg64 .x3).toNat by omega]

theorem byteGuard (base : Word) (s : State) :
    (program base).evalInst instructions[35]! s =
      if s.readReg64 .x3 = 0#64 then s.setPC (s.pc + 20) else s.advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, State.readReg]

private theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem subWord (base : Word) (s : State) :
    (program base).evalInst instructions[33]! s =
      (s.writeReg64 .x3 (s.readReg64 .x3 - 8#64)).advancePC := by
  change (s.writeReg64 .x3 (AddWithCarry64 (s.readReg64 .x3) (~~~(8#64)) true).1).advancePC = _
  rw [subtract]

theorem subByte (base : Word) (s : State) :
    (program base).evalInst instructions[38]! s =
      (s.writeReg64 .x3 (s.readReg64 .x3 - 1#64)).advancePC := by
  change (s.writeReg64 .x3 (AddWithCarry64 (s.readReg64 .x3) (~~~(1#64)) true).1).advancePC = _
  rw [subtract]

end Libp2p.Copy.ARM64
