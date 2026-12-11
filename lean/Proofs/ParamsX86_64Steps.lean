import Requirements.ParamsX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.Params.X86_64
open X86
open Libp2p.ShellSize.X86_64 (multiplied imul_low mov_store zero_reg32 return_step)

def added (s : Cpu) (rhs : Val) (size : Val) : Cpu :=
  ((s.setFlags (Flags.add .q s.regs.rax rhs s.flags)).setReg .q .rax (s.regs.rax + rhs)).setRip
    (s.rip + size)

def compared (s : Cpu) (lhs : Val) (size : Val) : Cpu :=
  (s.setFlags (Flags.sub .q lhs 0 s.flags)).setRip (s.rip + size)

def tested (s : Cpu) (lhs : Val) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q (lhs &&& 2) s.undefBit.1 s.flags)).setRip (s.rip + 8)

def selected (s : Cpu) : Cpu :=
  (s.setReg .q .rax (if s.flags.zf then s.regs.rcx else s.regs.rax)).setRip (s.rip + 4)

def effect (i : Fin 14) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => multiplied s .rax (indexValue s) 456 7
  | 1 => added s (tableStart s) 7
  | 2 => (s.setReg .q .rsi (s.regs.rdi + s.regs.rax)).setRip (s.rip + 4)
  | 3 => added s 320 6
  | 4 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rcx 0).setRip (s.rip + 2)
  | 5 => compared s (s.mem.readSize .q s.regs.rsi) 4
  | 6 => selected s
  | 7 => tested s (s.mem.readSize .q (s.regs.rsi + 8))
  | 8 => selected s
  | 9 => compared s (scoring s) 8
  | 10 => selected s
  | 11 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax} : Cpu).setRip (s.rip + 3)
  | 12 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 14) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 13 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change step ⟨.imulr .q .rax (.mem {base := some .rsi}) (some 456), 7⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, imul_low, multiplied, effect, indexValue]
  · change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1344}), 7⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Flags.addResult,
      effect, added, tableStart, tableField]
  · change step ⟨.lea .q .rsi {base := some .rdi, index := some .rax}, 4⟩ s = _
    simp [step, Cpu.stopped, Op.lockIllegal, running, Ea.offset, Regs.get, Scale.toVal, effect]
  · change step ⟨.bin .add .q (.reg .rax) (.imm 320), 6⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Flags.addResult, effect, added]
  · exact zero_reg32 s .rcx 2 running
  · change step ⟨.bin .cmp .q (.mem {base := some .rsi}) (.imm 0), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, effect, compared]
  · change step ⟨.cmov .e .q .rax (.reg .rcx), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cc.eval, Cpu.readOperand,
      Cpu.getReg, Regs.get, effect, selected]
  · change step ⟨.bin .test .q (.mem {base := some .rsi, disp := 8}) (.imm 2), 8⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, effect, tested]
  · change step ⟨.cmov .e .q .rax (.reg .rcx), 4⟩ s = selected s
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cc.eval, Cpu.readOperand,
      Cpu.getReg, Regs.get, selected]
  · change step ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 920}) (.imm 0), 8⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, effect, compared, scoring, scoringAddress]
  · change step ⟨.cmov .e .q .rax (.reg .rcx), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cc.eval, Cpu.readOperand,
      Cpu.getReg, Regs.get, effect, selected]
  · have h := mov_store s .rax .rdx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.Params.X86_64
