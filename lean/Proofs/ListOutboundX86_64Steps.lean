import Models.ListOutboundX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.ListOutbound.X86_64
open X86
open Libp2p.ShellSize.X86_64 (multiplied imul_low mov_store zero_reg32 return_step)

def advance (s : Cpu) (n : Nat) : Cpu := s.setRip (s.rip + BitVec.ofNat 64 n)
def add (s : Cpu) (rhs : Val) (n : Nat) : Cpu :=
  advance ((s.setFlags (Flags.add .q s.regs.rax rhs s.flags)).setReg .q .rax (s.regs.rax + rhs)) n
def mask (s : Cpu) : Cpu :=
  let v := s.regs.rax &&& 1#64
  advance ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rax v) 4

def effect (i : Fin 10) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => advance (s.setReg .q .rsi (s.mem.readSize .q s.regs.rsi)) 3
  | 1 => advance (s.setReg .d .rax (s.mem.readSize .d (s.regs.rdi + s.regs.rsi * 4))) 3
  | 2 => multiplied s .rax s.regs.rax 184 7
  | 3 => add s (s.mem.readSize .q (s.regs.rdx + 1328)) 7
  | 4 => add s s.regs.rdx 3
  | 5 => advance (s.setReg .q .rax (s.mem.readSize .q (s.regs.rax + 72))) 4
  | 6 => mask s
  | 7 => advance {s with mem := s.mem.writeSize .q s.regs.rcx s.regs.rax} 3
  | 8 => advance
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0) 2
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
theorem instruction_effect (i : Fin 10) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 9 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructions, sites, List.map_cons, List.map_nil, List.getElem_cons_zero,
      List.getElem_cons_succ]
  · simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, advance]
  · simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, advance]
    rfl
  · simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.getReg, Regs.get,
      imul_low, multiplied, effect]
  · simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Flags.addResult,
      effect, add, advance]
  · simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Regs.get, Flags.addResult, effect, add, advance]
  · simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, advance]
  · simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Regs.get, effect, mask, advance]
  · have h := mov_store s .rax .rcx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.ListOutbound.X86_64
