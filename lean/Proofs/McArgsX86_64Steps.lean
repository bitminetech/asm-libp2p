import Requirements.McArgsX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.McArgs.X86_64
open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store zero_reg32 return_step)

def advance (s : Cpu) (n : Nat) : Cpu := s.setRip (s.rip + BitVec.ofNat 64 n)

def store (s : Cpu) (p v : Val) (len : Nat) : Cpu :=
  advance {s with mem := s.mem.writeSize .q p v} len

def effect (i : Fin 11) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => advance (s.setReg .q .rax (s.mem.readSize .q (indexAddress s))) 7
  | 1 => store s (output s 0) s.regs.rax 3
  | 2 => advance (s.setReg .q .rax (s.mem.readSize .q (countAddress s))) 7
  | 3 =>
    let value := s.regs.rax <<< (1 : Nat)
    let (cf, s₁) := s.undefBit
    let (of, s₂) := s₁.undefBit
    let (af, s₃) := s₂.undefBit
    advance ((s₃.setFlags (Flags.shiftFlags .shl .q s.regs.rax value 1 cf of af s.flags)).setReg .q .rax value) 3
  | 4 => store s (output s 1) s.regs.rax 3
  | 5 => advance (s.setReg .q .rax (s.mem.readSize .q (entriesAddress s))) 7
  | 6 => store s (output s 2) s.regs.rax 3
  | 7 => advance (s.setReg .q .rax (s.mem.readSize .q (strideAddress s))) 7
  | 8 => store s (output s 3) s.regs.rax 3
  | 9 => advance ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0) 2
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (ReturnWord s)

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 11) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 10 → canonical (ReturnWord s) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructions, sites, List.map_cons, List.map_nil, List.getElem_cons_zero,
    List.getElem_cons_succ]
  · exact mov_load s .rax .rdi 1408 7 running
  · have h := mov_store s .rax .rsi 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact mov_load s .rax .rdi 1400 7 running
  · simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Regs.get, Flags.shiftCount, effect, advance]
  · have h := mov_store s .rax .rdx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact mov_load s .rax .rdi 1392 7 running
  · have h := mov_store s .rax .rcx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact mov_load s .rax .rdi 1416 7 running
  · have h := mov_store s .rax .r8 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.McArgs.X86_64
