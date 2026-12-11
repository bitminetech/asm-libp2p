import Proofs.CopyARM64Finish

namespace Libp2p.Copy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient)

def Rest (s : State) : State := ambient (s.setStatus .Running)

def Preserves (s t : State) : Prop :=
  Rest t = Rest s ∧ ∀ r : BitVec 5, 9 ≤ r.toNat →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem preservesInstruction (base : Word) (s : State) (i : Site) :
    Preserves s ((program base).evalInst instructions[i.val]! s) := by
  have members : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
      i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨
      i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨
      i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨
      i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 ∨
      i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 41 ∨
      i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 := by omega
  rcases members with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]
  all_goals
    have away (r : BitVec 5) (kept : 9 ≤ r.toNat) (k : BitVec 5) (scratch : k.toNat < 9) : r ≠ k := by
      intro equal
      rw [equal] at kept
      omega
    simp [Preserves, Rest, ambient, instructions, Program.evalInst, execInstWithSvc,
      checkAddrSPAligned, evalAddrMode, AddrMode.baseReg, checkRegSPAligned, extendVal,
      State.advancePC, State.setPC, State.setStatus, State.setMem, State.setPState, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, execAddSubImm, execAddSubShift, execMoveWide,
      execLogicalShift]
    all_goals
      repeat' split <;> simp_all [Preserves, Rest, ambient, State.advancePC, State.setPC,
        State.setStatus, State.setMem, State.setPState, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write]
    all_goals
      intro r kept
      simp (disch := decide) [away r kept]

theorem Observed.preserves {base : Word} {s t : State} {trail : List Event}
    (run : Observed base trail s t) : Preserves s t := by
  induction run with
  | done => exact ⟨rfl, fun _ _ => rfl⟩
  | @step r u endState site rest one tail ih =>
    cases one with
    | exec =>
      have keep := preservesInstruction base r site
      rw [getElem!_pos instructions site.val (show site.val < instructions.length from site.isLt)] at keep
      exact ⟨ih.1.trans keep.1, fun reg allowed => (ih.2 reg allowed).trans (keep.2 reg allowed)⟩

end Libp2p.Copy.ARM64
