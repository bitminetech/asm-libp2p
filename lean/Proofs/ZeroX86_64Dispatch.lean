import Proofs.ZeroX86_64Validate

namespace Libp2p.Zero.X86_64

open X86

set_option linter.unusedSimpArgs false in
theorem clearRax (s : Cpu) (live : s.ms = none) :
    let t := step instructions[9]! s
    t.rip = s.rip + 2#64 ∧ t.regs = { s.regs with rax := 0#64 } ∧
      t.mem = s.mem ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView]

set_option linter.unusedSimpArgs false in
theorem alignmentTest (s : Cpu) (live : s.ms = none) :
    let t := step instructions[10]! s
    t.rip = s.rip + 3#64 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.zf = (s.regs.rdx &&& 7#64 == 0#64) := by
  have collapse : (255#64 &&& 7#64) = 7#64 := rfl
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc, Size.mask, BitVec.and_assoc, collapse]

theorem dispatch {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (entry : s.rip = sitePC base 8)
    (jump : canonical (sitePC base 18) = true) :
    ∃ t, Run base [8, 9, 10, 11] s t ∧
      t.rip = sitePC base (loopSite (decide (s.regs.rdx &&& 7#64 = 0#64))) ∧
      t.mem = s.mem ∧ t.ms = none ∧
      t.regs = { s.regs with rsi := s.regs.rsi + s.regs.rdx, rax := 0#64 } := by
  let moved := step instructions[8]! s
  let cleared := step instructions[9]! moved
  let tested := step instructions[10]! cleared
  obtain ⟨advance, pc9, live9, mem9, regs9⟩ := registerStep (next := 9) .destination rfl image live entry
  change moved.rip = _ at pc9
  change moved.regs = _ at regs9
  obtain ⟨clearPC, clearRegs, clearMem, clearAlive⟩ := clearRax moved live9
  have atTest : cleared.rip = sitePC base 10 := by
    rw [show cleared.rip = _ from clearPC, pc9]
    exact fallThrough base 2 rfl
  have clear := single 9 (mem9 ▸ image) live9 pc9
  have test := single 10 (clearMem ▸ mem9 ▸ image) clearAlive atTest
  obtain ⟨testPC, testRegs, testMem, testAlive, flag⟩ := alignmentTest cleared clearAlive
  have atBranch : tested.rip = sitePC base 11 := by
    rw [show tested.rip = _ from testPC, atTest]
    exact fallThrough base 3 rfl
  obtain ⟨branch, pc, regs, mem, alive⟩ :=
    branchStep .alignment (testMem ▸ clearMem ▸ mem9 ▸ image) testAlive atBranch jump
  refine ⟨_, advance.trans (clear.trans (test.trans branch)), ?_,
    mem.trans (testMem.trans (clearMem.trans mem9)), alive, ?_⟩
  · have condition : Cc.eval .ne tested.flags = Bool.not ((s.regs.rdx &&& 7#64) == 0#64) := by
      change Bool.not tested.flags.zf = _
      change tested.flags.zf = _ at flag
      rw [flag, clearRegs, regs9]
      rfl
    change (step instructions[(11 : Site).val]! tested).rip = sitePC base
      (if Cc.eval .ne tested.flags then 18 else 12) at pc
    rw [pc, condition]
    by_cases aligned : s.regs.rdx &&& 7#64 = 0#64 <;> simp [aligned, loopSite]
  · rw [regs, testRegs, clearRegs, regs9]
    rfl

end Libp2p.Zero.X86_64
