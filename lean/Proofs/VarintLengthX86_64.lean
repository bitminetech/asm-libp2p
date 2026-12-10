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
