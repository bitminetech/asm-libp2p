import Requirements.StreamConnX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.StreamConn.X86_64
open X86
open Libp2p.ShellSize.X86_64 (multiplied imul_low mov_store zero_reg32 return_step mov_load)

def added (s : Cpu) : Cpu :=
  let rhs := tableStart s
  ((s.setFlags (Flags.add .q s.regs.rax rhs s.flags)).setReg .q .rax (s.regs.rax + rhs)).setRip
    (s.rip + 7)

def effect (i : Fin 7) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rax (inputOffset s)).setRip (s.rip + 3)
  | 1 => (s.setReg .q .rax (s.regs.rdi + s.regs.rax)).setRip (s.rip + 4)
  | 2 => multiplied s .rax (s.mem.readSize .q (s.regs.rax + 8)) 1680 8
  | 3 => added s
  | 4 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax} : Cpu).setRip (s.rip + 3)
  | 5 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 7) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 6 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := mov_load s .rax .rsi 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · change step ⟨.lea .q .rax {base := some .rdi, index := some .rax}, 4⟩ s = _
    simp [step, Cpu.stopped, Op.lockIllegal, running, Ea.offset, Regs.get, Scale.toVal, effect]
  · change step ⟨.imulr .q .rax (.mem {base := some .rax, disp := 8}) (some 1680), 8⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, imul_low, multiplied, effect, indexValue]
  · change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1296}), 7⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Flags.addResult,
      effect, added, tableStart, tableField, connectionStartField]
  · have h := mov_store s .rax .rdx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.StreamConn.X86_64
