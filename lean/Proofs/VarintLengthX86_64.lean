import Models.VarintLengthX86_64
import Std.Tactic.BVDecide

namespace Libp2p.VarintLength.X86_64

open X86

private theorem and_full (v : BitVec 64) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem load_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩ s
    after.regs = { s.regs with rdx := s.mem.readSize .q s.regs.rdi } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.writeView]

theorem initialize_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s
    after.regs = { s.regs with rax := 1 } ∧
    after.rip = s.rip + 5#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView, Value.trunc, Size.mask]

set_option linter.unusedSimpArgs false in
theorem compare_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
    after.regs = s.regs ∧ after.rip = s.rip + 7#64 ∧ after.mem = s.mem ∧ after.ms = none ∧
    after.flags.cf = decide (s.regs.rdx.toNat < 128) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subCF, Flags.fromResult,
    Value.uval, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
theorem branch_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 11#64) = true) :
    let after := step ⟨.jcc .b 9, 2⟩ s
    after.rip = (if s.flags.cf then s.rip + 11#64 else s.rip + 2#64) ∧
    after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  cases h : s.flags.cf <;>
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRip, Cpu.setRipChecked,
      Cc.eval, BitVec.add_assoc, h, target]

set_option linter.unusedSimpArgs false in
theorem jump_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 18446744073709551600#64) = true) :
    let after := step ⟨.jmp (.rel (-18)), 2⟩ s
    after.rip = s.rip + 18446744073709551600#64 ∧ after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRip, Cpu.setRipChecked,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, target]

set_option linter.unusedSimpArgs false in
theorem zero_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    after.regs = { s.regs with rax := 0 } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Flags.logic, Flags.fromResult, Value.writeView, Value.trunc, Size.mask]

theorem shift_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ s
    after.regs = { s.regs with rdx := s.regs.rdx >>> 7 } ∧
    after.rip = s.rip + 4#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg, Regs.get,
    Value.trunc, Size.mask, and_full, Flags.shiftCount, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]

theorem increment_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.un .inc .q (.reg .rax), 3⟩ s
    after.regs = { s.regs with rax := s.regs.rax + 1 } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Flags.addResult, Value.writeView,
    Value.trunc, Size.mask, and_full]

theorem store_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩ s
    after.mem = s.mem.writeSize .q s.regs.rsi s.regs.rax ∧
    after.rip = s.rip + 3#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, and_full]

theorem return_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let after := step ⟨.ret, 1⟩ s
    after.rip = s.mem.readSize .q s.regs.rsp ∧ after.mem = s.mem ∧
    after.regs = { s.regs with rsp := s.regs.rsp + 8 } ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
    target, Value.writeView]

/-- The continued loop executes compare, conditional branch, shift, increment and jump. -/
def iteration (s : Cpu) : Cpu :=
  [⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩, ⟨.jcc .b 9, 2⟩,
   ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩, ⟨.un .inc .q (.reg .rax), 3⟩,
   ⟨.jmp (.rel (-18)), 2⟩].foldl (fun state instruction => step instruction state) s

theorem iteration_effect (s : Cpu) (running : s.ms = none)
    (continued : 128 ≤ s.regs.rdx.toNat)
    (loopTarget : canonical s.rip = true)
    (exitTarget : canonical (s.rip + 18#64) = true) :
    let t := iteration s
    t.regs = { s.regs with rdx := s.regs.rdx >>> 7, rax := s.regs.rax + 1 } ∧
    t.rip = s.rip ∧ t.mem = s.mem ∧ t.ms = none := by
  unfold iteration
  simp only [List.foldl_cons, List.foldl_nil]
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
      a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have branchTarget : canonical (a.rip + 11#64) = true := by
    simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 branchTarget
  have flagFalse : a.flags.cf = false := by simp [compared.2.2.2.2, show ¬ s.regs.rdx.toNat < 128 by omega]
  simp only [flagFalse, Bool.false_eq_true, if_false] at branch
  let b := step ⟨.jcc .b 9, 2⟩ a
  change b.rip = a.rip + 2#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have shifted := shift_effect b branch.2.2.2
  let c := step ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ b
  change c.regs = { b.regs with rdx := b.regs.rdx >>> 7 } ∧ c.rip = b.rip + 4#64 ∧
      c.mem = b.mem ∧ c.ms = none at shifted
  have incremented := increment_effect c shifted.2.2.2
  let d := step ⟨.un .inc .q (.reg .rax), 3⟩ c
  change d.regs = { c.regs with rax := c.regs.rax + 1 } ∧ d.rip = c.rip + 3#64 ∧
      d.mem = c.mem ∧ d.ms = none at incremented
  have back : d.rip + 18446744073709551600#64 = s.rip := by
    rw [incremented.2.1, shifted.2.1, branch.1, compared.2.1]
    bv_decide
  have validBack : canonical (d.rip + 18446744073709551600#64) = true := by simpa [back] using loopTarget
  have jumped := jump_effect d incremented.2.2.2 validBack
  change (step ⟨.jmp (.rel (-18)), 2⟩ d).regs = _ ∧ _
  rw [jumped.2.1, incremented.1, shifted.1, branch.2.1, compared.1,
      jumped.1, back, jumped.2.2.1, incremented.2.2.1, shifted.2.2.1,
      branch.2.2.1, compared.2.2.1, jumped.2.2.2]
  simp

end Libp2p.VarintLength.X86_64
