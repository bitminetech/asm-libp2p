import Models.ByteEqualityARM64
import Proofs.ByteEquality
import Proofs.CopyARM64Steps

namespace Libp2p.ByteEquality.ARM64

open Arm64
open Libp2p.Copy.ARM64 (subtract)

theorem Run.trans {base : Address} {a b c : State} {xs ys : List Site}
    {es fs : List Event}
    (ab : Run base xs es a b) (bc : Run base ys fs b c) :
    Run base (xs ++ ys) (es ++ fs) a c := by
  induction ab with
  | done => exact bc
  | step one _ ih => exact .step one (ih bc)

theorem Run.first_return {base stop : Address} {s final : State} {sites events}
    (steps : Run base sites events s final)
    (outside : ∀ i : Site, stop ≠ pcAt base i) :
    StepsUntil (program base) (fun t => t.pc = stop) s final := by
  induction steps with
  | done => exact .refl _
  | @step index _ _ _ _ _ one _ ih =>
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

theorem single {base : Address} {s t : State} (i : Site)
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt base i)
    (effect : (program base).evalInst (instructions[i.val]'i.isLt) s = t) :
    Run base [i] [(s.pc, accessAt s i)] s t := by
  rw [← effect]
  exact .step (step_instruction image live i pc) (.done _)

set_option linter.unusedSimpArgs false in
theorem loadLeft (base : Address) (s : State) (grant : s.mem.canRead (s.readReg64 .x1) 1 = true) :
    (program base).evalInst instructions[19]! s =
      ((s.writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg64 x8
        ((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.readSized, MemWidth.bytes,
    State.writeReg, x8, grant]

set_option linter.unusedSimpArgs false in
theorem loadRight (base : Address) (s : State) (grant : s.mem.canRead (s.readReg64 .x2) 1 = true) :
    (program base).evalInst instructions[20]! s =
      ((s.writeReg64 .x2 (s.readReg64 .x2 + 1)).writeReg64 x9
        ((s.mem.read8 (s.readReg64 .x2)).zeroExtend 64)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.readSized, MemWidth.bytes,
    State.writeReg, x9, grant]

theorem countDec (base : Address) (s : State) :
    (program base).evalInst instructions[23]! s =
      (s.writeReg64 x6 (s.readReg64 x6 - 1#64)).advancePC := by
  change (s.writeReg64 x6 (AddWithCarry64 (s.readReg64 x6) (~~~(1#64)) true).1).advancePC = _
  rw [subtract]

end Libp2p.ByteEquality.ARM64
