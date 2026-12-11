import Proofs.CopyX86_64Validate

namespace Libp2p.Copy.X86_64

open X86

def Saves (s t : Cpu) : Prop :=
  t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧
  t.regs.r15 = s.regs.r15 ∧ t.regs.rdi = s.regs.rdi

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem stepSaves (s : Cpu) (live : s.ms = none) (site : Site)
    (a : site.val ≠ 49) (b : site.val ≠ 51) (c : site.val ≠ 53) :
    Saves s (step instructions[site.val]! s) := by
  have bound : site.val < 54 := site.isLt
  have valid :
    site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
    site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
    site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨
    site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 ∨
    site.val = 20 ∨ site.val = 21 ∨ site.val = 22 ∨ site.val = 23 ∨ site.val = 24 ∨
    site.val = 25 ∨ site.val = 26 ∨ site.val = 27 ∨ site.val = 28 ∨ site.val = 29 ∨
    site.val = 30 ∨ site.val = 31 ∨ site.val = 32 ∨ site.val = 33 ∨ site.val = 34 ∨
    site.val = 35 ∨ site.val = 36 ∨ site.val = 37 ∨ site.val = 38 ∨ site.val = 39 ∨
    site.val = 40 ∨ site.val = 41 ∨ site.val = 42 ∨ site.val = 43 ∨ site.val = 44 ∨
    site.val = 45 ∨ site.val = 46 ∨ site.val = 47 ∨ site.val = 48 ∨ site.val = 50 ∨
    site.val = 52 := by omega
  rcases valid with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]
  all_goals
    simp [Saves, instructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Regs.set,
      Cpu.writeMem, Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset] <;>
    simp [apply_ite, Cpu.halt, live, Regs.set]

theorem Saves.trans {a b c : Cpu} (ab : Saves a b) (bc : Saves b c) : Saves a c := by
  rcases ab with ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩
  rcases bc with ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩
  exact ⟨t1.trans s1, t2.trans s2, t3.trans s3, t4.trans s4, t5.trans s5, t6.trans s6, t7.trans s7, t8.trans s8⟩

theorem Run.saves {base : Val} {s t : Cpu} {trail : List Site} (run : Run base trail s t)
    (nonReturn : ∀ i ∈ trail, i.val < 49) : Saves s t := by
  induction run with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @next i _ _ _ _ one _ ih =>
    have digit := nonReturn i List.mem_cons_self
    have tail := fun j (h : j ∈ _) => nonReturn j (List.mem_cons_of_mem i h)
    cases one with
    | exec pc running fetched =>
      exact Saves.trans (stepSaves _ running i (by omega) (by omega) (by omega)) (ih tail)

end Libp2p.Copy.X86_64
