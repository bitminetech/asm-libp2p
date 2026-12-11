import Requirements.StreamIndexX86_64
import Proofs.HandleX86_64Steps

namespace Libp2p.StreamIndex.X86_64
open X86
open Libp2p.ShellSize.X86_64 (multiplied imul_low mov_load mov_store zero_reg32 return_step)
open Libp2p.Slot.X86_64 (advanced)
open Libp2p.Handle.X86_64 (shift)

def subtracted (s : Cpu) : Cpu :=
  let rhs := tableStart s
  advanced ((s.setFlags (Flags.sub .q s.regs.rax rhs s.flags)).setReg .q .rax (s.regs.rax - rhs)) 7

def effect (i : Fin 9) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => advanced (s.setReg .q .rax (inputOffset s)) 3
  | 1 => subtracted s
  | 2 => advanced (s.setReg .q .rcx 0x1d37a6f4e) 10
  | 3 => multiplied s .rax s.regs.rax s.regs.rcx 4
  | 4 => shift s .shr .rax 5 (s.regs.rax >>> (5 : Nat))
  | 5 => advanced (s.setReg .d .rax (Value.trunc .d s.regs.rax)) 2
  | 6 => advanced {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax} 3
  | 7 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 9) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 8 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := mov_load s .rax .rsi 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · change step ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := 1312}), 7⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Flags.subResult,
      effect, subtracted, advanced, tableStart, tableField, streamOffsetField]
  · change step ⟨.mov .q (.reg .rcx) (.imm 0x1d37a6f4e), 10⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, effect, advanced]
  · change step ⟨.imulr .q .rax (.reg .rcx) none, 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.getReg,
      Regs.get, imul_low, multiplied, effect]
  · change step ⟨.shift .shr .q (.reg .rax) (.imm8 5), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]
  · change step ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, effect, advanced]
  · have h := mov_store s .rax .rdx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.StreamIndex.X86_64
