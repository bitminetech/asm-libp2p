import Models.YamuxHeaderX86_64

namespace Libp2p.YamuxHeader.X86_64
open X86

theorem load_r9_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .r9) (.mem { base := some .rdi }), 3⟩ s
    after.regs = { s.regs with r9 := s.mem.readSize .q s.regs.rdi } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.writeView]

theorem load_r10_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .r10) (.mem { base := some .rsi }), 3⟩ s
    after.regs = { s.regs with r10 := s.mem.readSize .q s.regs.rsi } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.writeView]

theorem load_r11_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .r11) (.mem { base := some .rdx }), 3⟩ s
    after.regs = { s.regs with r11 := s.mem.readSize .q s.regs.rdx } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.writeView]

theorem load_rcx_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .rcx) (.mem { base := some .rcx }), 3⟩ s
    after.regs = { s.regs with rcx := s.mem.readSize .q s.regs.rcx } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.writeView]

theorem zero_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    after.regs = { s.regs with rax := 0 } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Flags.logic, Flags.fromResult, Value.writeView, Value.trunc, Size.mask]

theorem return_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let after := step ⟨.ret, 1⟩ s
    after.rip = s.mem.readSize .q s.regs.rsp ∧ after.mem = s.mem ∧
    after.regs = { s.regs with rsp := s.regs.rsp + 8 } ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
    target, Value.writeView]

theorem store_type_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .b (.mem {base := some .r8, disp := 1}) (.reg .r9), 4⟩ s
    after.mem = s.mem.writeSize .b (s.regs.r8 + 1) (Value.trunc .b s.regs.r9) ∧
    after.rip = s.rip + 4#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset]
theorem store_flags_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .w (.mem {base := some .r8, disp := 2}) (.reg .r10), 5⟩ s
    after.mem = s.mem.writeSize .w (s.regs.r8 + 2) (Value.trunc .w s.regs.r10) ∧
    after.rip = s.rip + 5#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset]
theorem store_id_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.mem {base := some .r8, disp := 4}) (.reg .r11), 4⟩ s
    after.mem = s.mem.writeSize .d (s.regs.r8 + 4) (Value.trunc .d s.regs.r11) ∧
    after.rip = s.rip + 4#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset]
theorem store_length_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.mem {base := some .r8, disp := 8}) (.reg .rcx), 4⟩ s
    after.mem = s.mem.writeSize .d (s.regs.r8 + 8) (Value.trunc .d s.regs.rcx) ∧
    after.rip = s.rip + 4#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset]

theorem store_version_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .b (.mem {base := some .r8}) (.imm 0), 4⟩ s
    after.mem = s.mem.writeSize .b s.regs.r8 0 ∧
    after.rip = s.rip + 4#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask]

theorem bswap_id_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bswap .d .r11, 3⟩ s
    after.regs = { s.regs with r11 := (Value.writeView .d s.regs.r11
      (Value.bswap .d (Value.trunc .d s.regs.r11))) } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set]

theorem bswap_length_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bswap .d .rcx, 2⟩ s
    after.regs = { s.regs with rcx := (Value.writeView .d s.regs.rcx
      (Value.bswap .d (Value.trunc .d s.regs.rcx))) } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set]

theorem rotate_flags_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.rot .rol .w (.reg .r10) (.imm8 8), 5⟩ s
    after.regs = { s.regs with r10 := (Value.writeView .w s.regs.r10
      (Flags.rotResult .rol .w (Value.trunc .w s.regs.r10) s.flags.cf 8)) } ∧
    after.rip = s.rip + 5#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set,
    Flags.rotMasked, Flags.rotReduced]

end Libp2p.YamuxHeader.X86_64
