import Proofs.WantsPartialX86_64Flags
import Proofs.QCloseX86_64Steps
import Proofs.McSentX86_64Steps

namespace Libp2p.WantsPartial.X86_64

open X86

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

private theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

theorem add_state (s : Cpu) (live : s.ms = none) :
    let t := step instructions[12]! s
    t.regs = s.regs.set .rax (s.regs.rax + s.mem.readSize .q s.regs.rsp) ∧
      t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧ t.ms = none := by
  rw [show instructions[12]! = (⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Value.writeView, Size.mask, wordMask, BitVec.and_allOnes, Flags.addResult]

theorem shift_right (s : Cpu) (live : s.ms = none) (r : GPR) (n : BitVec 8)
    (len : Nat) (small : n.toNat < 64) (someBits : n.toNat ≠ 0) :
    let t := step ⟨.shift .shr .q (.reg r) (.imm8 n), len⟩ s
    t.regs = s.regs.set r (s.regs.get r >>> n.toNat) ∧ t.mem = s.mem ∧
      t.rip = s.rip + BitVec.ofNat 64 len ∧ t.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Value.writeView, Size.mask,
    wordMask, BitVec.and_allOnes, Flags.shiftCount, Nat.mod_eq_of_lt small, someBits]

theorem and_flags (s : Cpu) (live : s.ms = none) :
    let t := step instructions[17]! s
    t.regs = s.regs.set .rax (s.regs.rax &&& s.regs.rcx) ∧ t.mem = s.mem ∧
      t.rip = s.rip + 3#64 ∧ t.ms = none := by
  rw [show instructions[17]! = (⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get,
    Value.trunc, Value.writeView, Size.mask, wordMask, BitVec.and_allOnes]

theorem keep_bit (s : Cpu) (live : s.ms = none) :
    let t := step instructions[18]! s
    t.regs = s.regs.set .rax (s.regs.rax &&& 1#64) ∧ t.mem = s.mem ∧
      t.rip = s.rip + 3#64 ∧ t.ms = none := by
  rw [show instructions[18]! = (⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get,
    Value.trunc, Value.writeView, Size.mask]
  apply congrArg (s.regs.set .rax)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_one]
  by_cases zero : i = 0
  · subst i
    simp
  · simp [zero]

theorem keep_peer_request (s : Cpu) (live : s.ms = none) :
    let t := step instructions[16]! s
    t.regs = s.regs.set .rcx (s.regs.rcx &&& 1#64) ∧ t.mem = s.mem ∧
      t.rip = s.rip + 3#64 ∧ t.ms = none := by
  rw [show instructions[16]! = (⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get,
    Value.trunc, Value.writeView, Size.mask]
  apply congrArg (s.regs.set .rcx)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_one]
  by_cases zero : i = 0
  · subst i
    simp
  · simp [zero]

theorem store_result (s : Cpu) (live : s.ms = none) :
    let t := step instructions[20]! s
    t.mem = s.mem.writeSize .q s.regs.rdx s.regs.rax ∧ t.regs = s.regs ∧
      t.rip = s.rip + 3#64 ∧ t.ms = none := by
  rw [show instructions[20]! = (⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
    Value.trunc, Size.mask, wordMask, BitVec.and_allOnes]

theorem zero_status (s : Cpu) (live : s.ms = none) :
    let t := step instructions[21]! s
    t.regs = s.regs.set .rax 0 ∧ t.mem = s.mem ∧ t.rip = s.rip + 2#64 ∧ t.ms = none := by
  rw [show instructions[21]! = (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get,
    Value.trunc, Value.writeView, Size.mask]

end Libp2p.WantsPartial.X86_64
