import Proofs.ZeroX86_64Trace

namespace Libp2p.Zero.X86_64

open X86

def descriptor (s : Cpu) : WordJob :=
  ⟨s.mem.readSize .q s.regs.rdi, s.mem.readSize .q (s.regs.rdi + 8#64),
    s.mem.readSize .q (s.regs.rdi + 16#64)⟩

def validationSites (j : WordJob) : List Site :=
  [0, 1, 2, 3] ++ if j.extent.toNat < j.offset.toNat then [] else [4, 5, 6, 7]

def validationData (j : WordJob) (p : Val) : List Access :=
  [(false, p, 8), (false, p + 8#64, 8)] ++
    if j.extent.toNat < j.offset.toNat then [] else [(false, p + 16#64, 8)]

private theorem operand_reg (s : Cpu) (reg : GPR) :
    operandValue s (.reg reg) = s.regs.get reg := by
  simp only [operandValue, Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask]
  exact BitVec.and_allOnes

theorem validate {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (entry : s.rip = sitePC base 0)
    (jump : canonical (sitePC base 25) = true) :
    let j := descriptor s
    ∃ t, Run base (validationSites j) s t ∧ dataLog (validationSites j) s = validationData j s.regs.rdi ∧ t.rip = sitePC base (if valid j then 8 else 25) ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
      t.regs.rdx = j.offset ∧ (valid j = true → t.regs.r8 = j.count) := by
  let j := descriptor s
  change ∃ t, Run base (validationSites j) s t ∧ dataLog (validationSites j) s = validationData j s.regs.rdi ∧ t.rip = sitePC base (if valid j then 8 else 25) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rsi = s.regs.rsi ∧
    t.regs.rdx = j.offset ∧ (valid j = true → t.regs.r8 = j.count)
  obtain ⟨first, pc1, live1, mem1, regs1⟩ :=
    descriptorStep (next := 1) .extent rfl image live entry
  obtain ⟨second, pc2, live2, mem2, regs2⟩ :=
    descriptorStep (next := 2) .offset rfl (mem1 ▸ image) live1 pc1
  obtain ⟨branch, pc3, regs3, mem3, live3⟩ :=
    compareBranch .offset ((mem2.trans mem1) ▸ image) live2 pc2 jump
  let u := step instructions[3]! (step instructions[2]! (step instructions[1]! (step instructions[0]! s)))
  let loaded := (s.regs.set .rcx j.extent).set .rdx j.offset
  have uregs : u.regs = loaded := by
    rw [show u.regs = _ from regs3, regs2, mem1, regs1]
    simp [loaded, j, descriptor, Regs.set]
  have umem : u.mem = s.mem := mem3.trans (mem2.trans mem1)
  have front : Run base [0, 1, 2, 3] s u := first.trans (second.trans branch)
  have atBranch : u.rip = sitePC base (if j.extent.toNat < j.offset.toNat then 25 else 4) := by
    change u.rip = _ at pc3
    rw [operand_reg, regs2, mem1, regs1] at pc3
    simpa [j, descriptor, Regs.get, Regs.set] using pc3
  have frontData : dataLog [0, 1, 2, 3] s = [(false, s.regs.rdi, 8), (false, s.regs.rdi + 8#64, 8)] := by
    change [(false, s.regs.rdi + 0#64 + 0#64, 8),
      (false, (step instructions[0]! s).regs.rdi + 0#64 + 8#64, 8)] = _
    change (step instructions[0]! s).regs = _ at regs1
    rw [BitVec.add_zero, BitVec.add_zero, BitVec.add_zero, regs1]
    rfl
  by_cases short : j.extent.toNat < j.offset.toNat
  · have bad : valid j = false := by
      have no : ¬j.offset ≤ j.extent := by change ¬j.offset.toNat ≤ j.extent.toNat; omega
      simp [valid, no]
    have pc := atBranch.trans (by rw [if_pos short])
    refine ⟨u, ?_, ?_, ?_, umem, live3, ?_, ?_, ?_, fun rejected => by simp [bad] at rejected⟩
    · simpa only [validationSites, if_pos short, List.append_nil] using front
    · simpa only [validationSites, validationData, if_pos short, List.append_nil] using frontData
    · simpa only [bad, Bool.false_eq_true, if_false] using pc
    all_goals rw [uregs]; rfl
  · have pc : u.rip = sitePC base 4 := atBranch.trans (by rw [if_neg short])
    obtain ⟨sub, atCount, live4, mem4, regs4⟩ :=
      registerStep (s := u) (next := 5) .remaining rfl (umem ▸ image) live3 pc
    obtain ⟨read, atCompare, live5, mem5, regs5⟩ :=
      descriptorStep (next := 6) .count rfl ((mem4.trans umem) ▸ image) live4 atCount
    obtain ⟨last, atExit, regs7, mem7, live7⟩ :=
      compareBranch .count ((mem5.trans (mem4.trans umem)) ▸ image) live5 atCompare jump
    let t := step instructions[7]! (step instructions[6]! (step instructions[5]! (step instructions[4]! u)))
    let left := j.extent - j.offset
    let all := (loaded.set .rcx left).set .r8 j.count
    have complete : t.regs = all := by
      rw [show t.regs = _ from regs7, regs5, mem4, umem, regs4, uregs]
      rfl
    have next : t.rip = sitePC base (if left.toNat < j.count.toNat then 25 else 8) := by
      change t.rip = _ at atExit
      rw [operand_reg, regs5, mem4, umem, regs4, uregs] at atExit
      simpa [loaded, left, j, descriptor, Regs.get, Regs.set] using atExit
    have offsetFit : j.offset ≤ j.extent := by change j.offset.toNat ≤ j.extent.toNat; omega
    have fit : valid j = decide (j.count.toNat ≤ left.toNat) := by simp [valid, offsetFit, BitVec.le_def, left]
    refine ⟨t, ?_, ?_, ?_, mem7.trans (mem5.trans (mem4.trans umem)), live7, ?_, ?_, ?_, ?_⟩
    · simpa only [validationSites, if_neg short] using front.trans (sub.trans (read.trans last))
    · rw [validationSites, if_neg short, front.dataAppend, frontData, validationData, if_neg short]
      have tailData : dataLog [4, 5, 6, 7] u = [(false, s.regs.rdi + 16#64, 8)] := by
        change [(false, (step instructions[4]! u).regs.rdi + 0#64 + 16#64, 8)] = _
        change (step instructions[4]! u).regs = _ at regs4
        rw [BitVec.add_zero, regs4, uregs]
        rfl
      rw [tailData]
    · rw [next, fit]
      by_cases h : left.toNat < j.count.toNat
      · simp [h, show ¬ j.count.toNat ≤ left.toNat by omega]
      · simp [h, show j.count.toNat ≤ left.toNat by omega]
    all_goals try intro _
    all_goals rw [complete]; rfl

end Libp2p.Zero.X86_64
