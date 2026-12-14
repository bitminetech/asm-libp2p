import Proofs.KeepOutboundARM64Init

namespace Libp2p.KeepOutbound.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags compare_carry)

private def compareSite (case : Fin 3) : Nat :=
  match case with
  | 0 => 15
  | 1 => 29
  | 2 => 31

private def branchTarget (case : Fin 3) : Nat := if case = 0 then 27 else 58

private def compareLeft (case : Fin 3) : Reg := .gpr (if case = 1 then 22 else 23)

private def compareRight (case : Fin 3) : Reg :=
  .gpr (if case = 0 then 20 else if case = 1 then 25 else 21)

private def branchOffset (case : Fin 3) : Address :=
  BitVec.ofNat 64 (4 * (branchTarget case - (compareSite case + 1)))

private theorem decode_compare (case : Fin 3) :
    instructions[compareSite case]! = compare (compareLeft case) (compareRight case) ∧
    instructions[compareSite case + 1]! = .bCond .CS (branchOffset case) := by
  revert case
  decide +kernel

theorem boundBranch {base : Address} {s : State} (case : Fin 3)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = atSite base (compareSite case)) :
    let left := s.readReg64 (compareLeft case)
    let right := s.readReg64 (compareRight case)
    ∃ t, Run base [(atSite base (compareSite case),none),(atSite base (compareSite case + 1),none)] s t ∧
      t.pc = atSite base (if right.toNat ≤ left.toNat then branchTarget case else compareSite case + 2) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.regs = s.regs := by
  let n := compareSite case
  let left := s.readReg64 (compareLeft case)
  let right := s.readReg64 (compareRight case)
  have bound : ∀ k : Fin 3, compareSite k + 1 < words.length := by decide +kernel
  obtain ⟨decoded0, decoded1⟩ := decode_compare case
  let compared := (s.setPState (compareFlags left right)).advancePC
  have cmp : Step base n s compared := by
    have fetched := stepAt image running ⟨n, Nat.lt_of_succ_lt (bound case)⟩ pc decoded0 trivial
    rw [compare_effect] at fetched
    exact fetched
  have p0 : compared.pc = atSite base (n + 1) := by
    change s.pc + 4 = _
    rw [pc]
    exact nextPC base n
  let target := atSite base (if right.toNat ≤ left.toNat then branchTarget case else n + 2)
  let t := compared.setPC target
  have branch : Step base (n + 1) compared t := by
    have fetched := stepAt (s := compared) image running ⟨n + 1, bound case⟩ p0 decoded1 trivial
    have effect : (program base).evalInst (.bCond .CS (branchOffset case)) compared = t := by
      have offset : (atSite base (n + 1) + branchOffset case) = atSite base (branchTarget case) := by
        have indices : ∀ k : Fin 3, 4 * (compareSite k + 1) +
            4 * (branchTarget k - (compareSite k + 1)) = 4 * branchTarget k := by decide +kernel
        unfold branchOffset atSite
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, indices]
      have carry : compared.pstate.c = decide (right.toNat ≤ left.toNat) := compare_carry left right
      change ((if compared.pstate.c then compared.setPC (compared.pc + branchOffset case)
        else compared.advancePC) = t)
      by_cases above : right.toNat ≤ left.toNat
      · simp [t, target, carry, above, p0, offset]
      · simp only [carry, above, decide_false, Bool.false_eq_true, if_false, t, target]
        have advance : compared.pc + 4 = atSite base (n + 2) := p0 ▸ nextPC base (n + 1)
        change compared.setPC (compared.pc + 4) = _
        rw [advance]
    exact effect ▸ fetched
  exact ⟨t, .next cmp (.next branch (.done t)), rfl, running, rfl, rfl, rfl⟩

end Libp2p.KeepOutbound.ARM64
