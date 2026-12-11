import Models.ZeroX86_64
import Proofs.CopyX86_64Steps

namespace Libp2p.Zero.X86_64

open X86

private theorem and_full (v : BitVec 64) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem Run.trans {base : Val} {s t u : Cpu} {left right : List Site}
    (first : Run base left s t) (rest : Run base right t u) :
    Run base (left ++ right) s u := by
  induction first with
  | refl => exact rest
  | next one _ ih => exact .next one (ih rest)

theorem single {base : Val} {s : Cpu} (site : Site) (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base site) :
    Run base [site] s (step instructions[site.val]! s) :=
  .next (.exec pc live (fetch_site base s site.val site.isLt image pc)) (.refl _)

set_option linter.unusedSimpArgs false in
theorem storeWord (s : Cpu) (live : s.ms = none) (zero : s.regs.rax = 0#64) :
    let t := step instructions[14]! s
    t.mem = s.mem.writeSize .q s.regs.rsi 0#64 ∧ t.regs = s.regs ∧
    t.rip = s.rip + 3#64 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.writeMem,
    Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask, zero]

set_option linter.unusedSimpArgs false in
theorem storeByte (s : Cpu) (live : s.ms = none) (zero : s.regs.rax = 0#64) :
    let t := step instructions[20]! s
    t.mem = s.mem.write s.regs.rsi 0#8 ∧ t.regs = s.regs ∧
    t.rip = s.rip + 2#64 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.writeMem,
    Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask, zero]
  change s.mem.writeSize .b s.regs.rsi (Value.trunc .b 0#64) = _
  rw [Libp2p.VarintPut.X86_64.write_byte]
  rfl

set_option linter.unusedSimpArgs false in
theorem advanceWord (s : Cpu) (running : s.ms = none) :
    let t := step instructions[15]! s
    t.regs = { s.regs with rsi := s.regs.rsi + 8 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 4 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem advanceByte (s : Cpu) (running : s.ms = none) :
    let t := step instructions[21]! s
    t.regs = { s.regs with rsi := s.regs.rsi + 1 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem recedeWord (s : Cpu) (running : s.ms = none) :
    let t := step instructions[16]! s
    t.regs = { s.regs with r8 := s.regs.r8 - 8 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 4 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem recedeByte (s : Cpu) (running : s.ms = none) :
    let t := step instructions[22]! s
    t.regs = { s.regs with r8 := s.regs.r8 - 1 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

end Libp2p.Zero.X86_64
