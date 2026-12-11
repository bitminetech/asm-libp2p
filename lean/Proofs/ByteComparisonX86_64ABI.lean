import Proofs.ByteComparisonX86_64Unequal

namespace Libp2p.ByteComparison.X86_64

open X86
open ByteEquality.X86_64 (Saves)
open Libp2p.VarintLength.X86_64 (ambient)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem stepSaves (s : Cpu) (live : s.ms = none) (site : Site)
    :
    Saves s (step instructions[site.val]! s) := by
  have bound : site.val < 23 := site.isLt
  have valid : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
    site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
    site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨
    site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 ∨
    site.val = 20 ∨ site.val = 21 ∨ site.val = 22 := by omega
  rcases valid with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]
  all_goals
    simp [Saves, instructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Regs.set,
      Cpu.push, Cpu.writeMem, Cpu.readMem, Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset] <;>
    simp [apply_ite, Cpu.halt, live, Regs.set]

theorem Run.saves {base : Val} {s t : Cpu} {trail : List Site} (run : Run base trail s t) :
    Saves s t := by
  induction run with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | next one _ ih =>
    obtain ⟨_, running, _, rfl⟩ := one
    exact ByteEquality.X86_64.Saves.trans (stepSaves _ running _) ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem stepAmbient (s : Cpu) (live : s.ms = none) (site : Site)
    :
    ambient (step instructions[site.val]! s) = ambient s := by
  have bound : site.val < 23 := site.isLt
  have valid : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
    site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
    site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨
    site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 ∨
    site.val = 20 ∨ site.val = 21 ∨ site.val = 22 := by omega
  rcases valid with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]
  all_goals
    simp [ambient, instructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Regs.set,
      Cpu.push, Cpu.writeMem, Cpu.readMem, Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset] <;>
    try simp [apply_ite, Cpu.halt, live, Regs.set]
  all_goals repeat' (first | split | simp_all [Cpu.undefBit])

theorem Run.ambient {base : Val} {s t : Cpu} {trail : List Site} (run : Run base trail s t) :
    ambient t = ambient s := by
  induction run with
  | refl => rfl
  | next one _ ih =>
    obtain ⟨_, running, _, rfl⟩ := one
    exact ih.trans (stepAmbient _ running _)

end Libp2p.ByteComparison.X86_64
