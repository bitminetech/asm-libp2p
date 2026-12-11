import Proofs.ZeroX86_64Reference

namespace Libp2p.Zero.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem stepSaves (s : Cpu) (live : s.ms = none) (site : Site)
    :
    Saves s (step instructions[site.val]! s) := by
  have bound : site.val < 27 := site.isLt
  have valid :
    site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
    site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
    site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨
    site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 ∨
    site.val = 20 ∨ site.val = 21 ∨ site.val = 22 ∨ site.val = 23 ∨ site.val = 24 ∨
    site.val = 25 ∨ site.val = 26 := by omega
  rcases valid with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]
  all_goals
    simp [Saves, instructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Regs.set,
      Cpu.writeMem, Cpu.readMem, Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset] <;>
    simp [apply_ite, Cpu.halt, live, Regs.set]

theorem Saves.trans {a b c : Cpu} (ab : Saves a b) (bc : Saves b c) : Saves a c := by
  rcases ab with ⟨s1, s2, s3, s4, s5, s6, s7⟩
  rcases bc with ⟨t1, t2, t3, t4, t5, t6, t7⟩
  exact ⟨t1.trans s1, t2.trans s2, t3.trans s3, t4.trans s4, t5.trans s5, t6.trans s6, t7.trans s7⟩

theorem Run.saves {base : Val} {s t : Cpu} {trail : List Site} (run : Run base trail s t) :
    Saves s t := by
  induction run with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | next one _ ih =>
    cases one with
    | exec _ running _ => exact Saves.trans (stepSaves _ running _) ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem stepAmbient (s : Cpu) (live : s.ms = none) (site : Site)
    :
    ambient (step instructions[site.val]! s) = ambient s := by
  have bound : site.val < 27 := site.isLt
  have valid :
    site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
    site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
    site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨
    site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 ∨
    site.val = 20 ∨ site.val = 21 ∨ site.val = 22 ∨ site.val = 23 ∨ site.val = 24 ∨
    site.val = 25 ∨ site.val = 26 := by omega
  rcases valid with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]
  all_goals
    simp [ambient, instructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Regs.set,
      Cpu.writeMem, Cpu.readMem, Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset] <;>
    try simp [apply_ite, Cpu.halt, live, Regs.set]
  all_goals repeat' (first | split | simp_all [Cpu.undefBit])

theorem Run.ambient {base : Val} {s t : Cpu} {trail : List Site} (run : Run base trail s t) :
    ambient t = ambient s := by
  induction run with
  | refl => rfl
  | next one _ ih =>
    cases one with
    | exec _ running _ => exact ih.trans (stepAmbient _ running _)

end Libp2p.Zero.X86_64
