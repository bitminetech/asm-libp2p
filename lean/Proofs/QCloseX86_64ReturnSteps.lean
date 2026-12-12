import Proofs.QCloseX86_64Memory
import Proofs.PeerX86_64Gate

namespace Libp2p.QClose.X86_64

open X86
open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

theorem test_effect (s : Cpu) (live : s.ms = none) :
    let t := step instructions[9]! s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 3#64 ∧
      t.flags.zf = (s.regs.rax == 0) ∧ t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s := by
  rw [show instructions[9]! = (⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ : Instr) from rfl,
    Peer.X86_64.test_rax s live]
  exact ⟨rfl, rfl, live, rfl, Peer.X86_64.test_zero s, rfl, rfl⟩

theorem jump_effect (s : Cpu) (live : s.ms = none)
    (canonicalTaken : canonical (s.rip + 2#64 + 20#64) = true) :
    let t := step instructions[10]! s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.rip = (if s.flags.zf then s.rip + 2#64 else s.rip + 2#64 + 20#64) ∧
    t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s := by
  rw [show instructions[10]! = (⟨.jcc .ne 20, 2⟩ : Instr) from rfl]
  by_cases zf : s.flags.zf = true <;>
    simp [step, Cpu.stopped, Op.lockIllegal, live, Cc.eval, zf, Cpu.setRipChecked,
      Cpu.setRip, canonicalTaken, ambient]

theorem write_handle (s : Cpu) (live : s.ms = none) :
    let t := step instructions[14]! s
    t.mem = s.mem.writeSize .q (s.regs.rcx + s.regs.rdx + 16#64) s.regs.r8 ∧
    t.regs = s.regs ∧ t.rip = s.rip + 5#64 ∧ t.ms = none := by
  rw [show instructions[14]! =
    (⟨.mov .q (.mem {base := some .rcx, index := some .rdx, disp := 16}) (.reg .r8), 5⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask]
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Scale.toVal, mask]

theorem finish_stack (s : Cpu) (live : s.ms = none) :
    let t := step instructions[15]! s
    t.regs = {s.regs with rsp := s.regs.rsp + 40#64} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 4#64 ∧ t.ms = none :=
  MplexHeader.X86_64.add_effect s live .rsp (40#64)

end Libp2p.QClose.X86_64
