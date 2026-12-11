import X86.Theorems
import Requirements.PeerTopicAtX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.PeerTopicAt.X86_64
open X86
open Libp2p.ShellSize.X86_64 (multiplied imul_low mov_load mov_store zero_reg32 return_step)

def added (s : Cpu) (rhs : Val) (width : Nat) : Cpu :=
  ((s.setFlags (Flags.add .q s.regs.rax rhs s.flags)).setReg .q .rax (s.regs.rax + rhs)).setRip
    (s.rip + BitVec.ofNat 64 width)

def shifted (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rax (s.regs.get .rax <<< (6 : Nat))
           flags := Flags.shiftFlags .shl .q (s.regs.get .rax) (s.regs.get .rax <<< (6 : Nat)) 6
             (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
             (s.oracle.bits (s.oracle.cursor + 2)) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 3 }
           rip := s.rip + 4 }

def effect (i : Fin 8) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rax (topicCount s)).setRip (s.rip + 7)
  | 1 => multiplied s .rax s.regs.rax (peerIndex s) 4
  | 2 => added s (topicIndex s) 4
  | 3 => shifted s
  | 4 => added s (tableStart s) 7
  | 5 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax} : Cpu).setRip (s.rip + 3)
  | 6 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 8) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 7 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mov_load s .rax .rdi 1352 7 running
  · change step ⟨.imulr .q .rax (.mem {base := some .rsi}) none, 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, imul_low, multiplied, effect, peerIndex]
  · change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Flags.addResult,
      effect, added, topicIndex]
  · change step ⟨.shift .shl .q (.reg .rax) (.imm8 6), 4⟩ s = shifted s
    rw [X86.step_shift_reg_nonzero .shl .q .rax 6 (by exact running) (by decide)]
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [shifted, Cpu.getReg, Value.writeView, Value.trunc, Size.mask, Flags.shiftCount,
      Regs.get, Regs.set, mask]
  · change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1360}), 7⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Flags.addResult,
      effect, added, tableStart, tableField, peerTopicOffsetField]
  · have h := mov_store s .rax .rdx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.PeerTopicAt.X86_64
