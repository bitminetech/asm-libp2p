import Models.PromiseDropPeerX86_64
import Proofs.PeerOtherX86_64Steps

namespace Libp2p.PromiseDropPeer.X86_64
open X86
open Libp2p.PeerOther.X86_64 (load cmp branch zero)

def stepEffectWith (back : Val) (s : Cpu) : Nat → Cpu
  | 0 => load s .rsi s.regs.rsi 3
  | 1 => load s .rax (s.regs.rdi + 1440) 7
  | 2 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.rdi s.flags)).setReg .q .rax
      (s.regs.rax + s.regs.rdi)).setRip (s.rip + 3)
  | 3 => (s.setReg .d .rcx 1024).setRip (s.rip + 5)
  | 4 =>
    let (af, next) := s.undefBit
    (next.setFlags (Flags.logic .q s.regs.rcx af s.flags)).setRip (s.rip + 3)
  | 5 => branch s .e 21
  | 6 => cmp s .q s.regs.rsi (s.mem.readSize .q s.regs.rax) 3
  | 7 => branch s .ne 7
  | 8 => ({s with mem := s.mem.writeSize .q s.regs.rax vacant} : Cpu).setRip (s.rip + 7)
  | 9 => ((s.setFlags (Flags.add .q s.regs.rax 56 s.flags)).setReg .q .rax
      (s.regs.rax + 56)).setRip (s.rip + 4)
  | 10 => ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx
      (s.regs.rcx - 1)).setRip (s.rip + 3)
  | 11 => s.setRipChecked (s.rip + 2#64 + back)
  | 12 => zero s
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")

abbrev stepEffect := stepEffectWith backDelta

private theorem backEffect (s : Cpu) (back : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel back), 2⟩ s = stepEffectWith back s 11 :=
  ShellAddress.X86_64.jump s back 2 running

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

private theorem storeImm (s : Cpu) (v : Val) (running : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax}) (.imm v), 7⟩ s =
      ({s with mem := s.mem.writeSize .q s.regs.rax v} : Cpu).setRip (s.rip + 7) := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset, Regs.get, Scale.toVal]

private theorem site0 (s : Cpu) (running : s.ms = none) :
    step instructions[0] s = stepEffect s 0 := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ s = _
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  exact congrArg (fun p => load s .rsi p 3) (BitVec.add_zero _)

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1] s = stepEffect s 1 := by
  exact ShellSize.X86_64.mov_load _ _ _ _ _ running

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2] s = stepEffect s 2 := by
  exact ShellSize.X86_64.add_reg _ _ _ _ running

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3] s = stepEffect s 3 := by
  exact ShellSize.X86_64.mov_imm _ _ _ _ _ running

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4] s = stepEffect s 4 := by
  exact ShellSize.X86_64.test_zero _ _ _ running

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5] s = stepEffect s 5 := by
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6] s = stepEffect s 6 := by
  change step ⟨.bin .cmp .q (.reg .rsi) (.mem {base := some .rax}), 3⟩ s =
      cmp s .q s.regs.rsi (s.mem.readSize .q s.regs.rax) 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Regs.get, Scale.toVal,
    cmp, BitVec.add_assoc]

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7] s = stepEffect s 7 := by
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8] s = stepEffect s 8 := by
  change step ⟨.mov .q (.mem {base := some .rax}) (.imm (-1)), 7⟩ s =
    ({s with mem := s.mem.writeSize .q s.regs.rax vacant} : Cpu).setRip (s.rip + 7)
  rw [storeImm _ _ running, show (-1 : Val) = vacant by decide +kernel]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9] s = stepEffect s 9 := by
  exact ShellSize.X86_64.add_imm _ _ _ _ running

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10] s = stepEffect s 10 := by
  change step ⟨.un .dec .q (.reg .rcx), 3⟩ s =
      ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx
        (s.regs.rcx - 1)).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.subResult]

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11] s = stepEffect s 11 := by
  have op : instructions[11] = ⟨.jmp (.rel backDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (backEffect s backDelta running)

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12] s = stepEffect s 12 := by
  exact ShellSize.X86_64.zero_reg32 _ _ _ running

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13] s = stepEffect s 13 := by
  change step ⟨.ret, 1⟩ s = _
  change _ = if canonical (s.mem.readSize .q s.regs.rsp)
    then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")
  by_cases target : canonical (s.mem.readSize .q s.regs.rsp) = true
  · rw [if_pos target]
    exact ShellSize.X86_64.return_step s running target
  · simp only [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Bool.false_or, Bool.or_false, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Cpu.readMem, Regs.get, target, Option.isSome_none, if_false]

theorem instruction_effect (i : Fin 14) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have site : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site0 s running
  · exact site1 s running
  · exact site2 s running
  · exact site3 s running
  · exact site4 s running
  · exact site5 s running
  · exact site6 s running
  · exact site7 s running
  · exact site8 s running
  · exact site9 s running
  · exact site10 s running
  · exact site11 s running
  · exact site12 s running
  · exact site13 s running

end Libp2p.PromiseDropPeer.X86_64
