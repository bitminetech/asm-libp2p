import Models.VarintLengthX86_64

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

end Libp2p.VarintLength.X86_64
