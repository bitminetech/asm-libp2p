import Proofs.ByteComparisonARM64Bounds
import Proofs.ByteEqualityARM64Frame

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address clear)
open VarintLength.ARM64 (ambient)

def platform (s : State) : State :=
  ambient { s with sp := 0, status := .Running }

def Stable (s t : State) : Prop :=
  platform t = platform s ∧
    ∀ r : BitVec 5, 10 ≤ r.toNat ∧ r.toNat < 29 → t.regs.read r = s.regs.read r

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem preservesInstruction (base : Address) (s : State) (i : Site) :
    Stable s ((program base).evalInst instructions[i.val]! s) := by
  have members : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
      i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨
      i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨
      i.val = 20 ∨ i.val = 21 ∨ i.val = 22 := by omega
  rcases members with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]
  all_goals
    have away (r : BitVec 5) (kept : 10 ≤ r.toNat ∧ r.toNat < 29) (k : BitVec 5) (scratch : k.toNat < 10 ∨ 29 ≤ k.toNat) : r ≠ k := by
      intro equal
      rw [equal] at kept
      omega
    simp [Stable, platform, ambient, instructions, Program.evalInst, execInstWithSvc,
      checkAddrSPAligned, evalAddrMode, AddrMode.baseReg, checkRegSPAligned, extendVal,
      State.advancePC, State.setPC, State.setStatus, State.setMem, State.setPState, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, execStp, execAddSubImm, execAddSubShift, execMoveWide,
      execLogicalShift, execLdp, clear]
    all_goals
      repeat' split <;> simp_all [Stable, platform, ambient, State.advancePC, State.setPC,
        State.setStatus, State.setMem, State.setPState, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write]
    all_goals
      intro r low high
      simp (disch := decide) [away r ⟨low, high⟩]

theorem Run.stable {base : Address} {s t : State} {events} (run : Run base events s t) : Stable s t := by
  induction run with
  | done => exact ⟨rfl, fun _ _ => rfl⟩
  | @wrapper site es r u v one _ ih =>
    obtain ⟨_, _, _, rfl⟩ := one
    have keep := preservesInstruction base r site
    rw [getElem!_pos instructions site.val site.isLt] at keep
    exact ⟨ih.1.trans keep.1, fun reg allowed => (ih.2 reg allowed).trans (keep.2 reg allowed)⟩
  | @callee sites a b r u v one _ ih =>
    have keep := one.preserves
    exact ⟨ih.1.trans (congrArg (fun s : State => { s with sp := 0 }) keep.1),
      fun reg allowed => (ih.2 reg allowed).trans (keep.2 reg allowed.1)⟩

end Libp2p.ByteComparison.ARM64
