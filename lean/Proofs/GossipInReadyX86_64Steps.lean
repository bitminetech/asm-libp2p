import Proofs.GossipInReadyX86_64Between

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private theorem allBits (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem addState (s : Cpu) (live : s.ms = none) :
    let t := step instructions[14]! s
    t.regs = s.regs.set .rax (s.regs.rax + s.mem.readSize .q s.regs.rsp) ∧
    t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧ t.ms = none := by
  simp [instructions, sites, stack, show ((0 : Int) : Val) = 0#64 from rfl, Flags.addResult, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg,
    Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Value.trunc,
    Value.writeView, Size.mask, allBits]

theorem storeStream (s : Cpu) (live : s.ms = none) :
    let t := step instructions[16]! s
    t.mem = s.mem.writeSize .q (s.regs.rax + 88#64) s.regs.rcx ∧
    t.regs = s.regs ∧ t.rip = s.rip + 4#64 ∧ t.ms = none := by
  simp [instructions, sites, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem,
    Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, allBits]

theorem maskFlags (s : Cpu) (live : s.ms = none) :
    let t := step instructions[17]! s
    let a := s.regs.rax + 72#64
    t.mem = s.mem.writeSize .q a (resetNegotiation (s.mem.readSize .q a)) ∧
    t.regs = s.regs ∧ t.rip = s.rip + 5#64 ∧ t.ms = none := by
  simp [instructions, sites, resetNegotiation_mask, step, Cpu.stopped, Op.lockIllegal, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, allBits]

theorem zeroStatus (s : Cpu) (live : s.ms = none) :
    let t := step instructions[18]! s
    t.regs = s.regs.set .rax 0 ∧ t.mem = s.mem ∧ t.rip = s.rip + 2#64 ∧ t.ms = none := by
  simp [instructions, sites, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Regs.get, Value.trunc, Value.writeView, Size.mask]

end Libp2p.GossipInReady.X86_64
