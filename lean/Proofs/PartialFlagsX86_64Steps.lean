import Models.PartialFlagsX86_64
import Proofs.SeenDeliveredX86_64Steps
import Proofs.ParamsX86_64Steps

namespace Libp2p.PartialFlags.X86_64
open X86
open Libp2p.SeenDelivered.X86_64 (load cmp branch zero)
open Libp2p.ShellSize.X86_64 (multiplied imul_low return_step)

def add (s : Cpu) (dst : GPR) (left right : Word) (len : Nat) : Cpu :=
  ((s.setFlags (Flags.add .q left right s.flags)).setReg .q dst (left + right)).setRip
    (s.rip + BitVec.ofNat 64 len)

def test (s : Cpu) (word : Word) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q (word &&& 64#64) s.undefBit.1 s.flags)).setRip
    (s.rip + 9#64)

def shr (s : Cpu) : Cpu :=
  let bits := s.regs.rax
  let result := bits >>> (3 : Nat)
  let (cf, next) := s.undefBit
  let (ofl, after) := next.undefBit
  let (af, final) := after.undefBit
  ((final.setFlags (Flags.shiftFlags .shr .q bits result 3 cf ofl af s.flags)).setReg .q .rax result).setRip
    (s.rip + 4#64)

def mask (s : Cpu) : Cpu :=
  let bits := Value.trunc .d (Value.trunc .d s.regs.rax &&& Value.trunc .d 3#64)
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d bits af s.flags)).setReg .d .rax bits).setRip (s.rip + 3#64)

def stepEffect (s : Cpu) : Nat → Cpu
  | 0 => zero s .rax 2
  | 1 => cmp s .q (s.mem.readSize .q (s.regs.rdi + 1216#64)) 0 8
  | 2 => branch s .e 66
  | 3 => load s .rax s.regs.rsi 3
  | 4 => multiplied s .rcx s.regs.rax 184 7
  | 5 => add s .rcx s.regs.rcx (s.mem.readSize .q (s.regs.rdi + 1328#64)) 7
  | 6 => test s (s.mem.readSize .q (s.regs.rdi + s.regs.rcx + 72#64))
  | 7 => branch s .e 36
  | 8 => multiplied s .rax s.regs.rax (s.mem.readSize .q (s.regs.rdi + 1352#64)) 8
  | 9 => add s .rax s.regs.rax (s.mem.readSize .q (s.regs.rsi + 8#64)) 4
  | 10 => multiplied s .rax s.regs.rax 64 4
  | 11 => add s .rax s.regs.rax (s.mem.readSize .q (s.regs.rdi + 1360#64)) 7
  | 12 => load s .rax (s.regs.rdi + s.regs.rax) 4
  | 13 => shr s
  | 14 => mask s
  | 15 => s.setRipChecked (s.rip + 2#64 + 2#64)
  | 16 => zero s .rax 2
  | 17 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax} : Cpu).setRip
            (s.rip + 3#64)
  | 18 => zero s .rax 2
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8#64)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 20) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
      i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ShellSize.X86_64.zero_reg32 s .rax 2 running
  · change step ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 1216}) (.imm 0), 8⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, stepEffect, cmp]
  · exact ShellSize.X86_64.conditional_branch s .e 66 2 running
  · simpa [stepEffect, load] using ShellSize.X86_64.mov_load s .rax .rsi 0 3 running
  · exact ShellSize.X86_64.mul_immediate s .rcx .rax 184 7 running
  · change step ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rdi, disp := 1328}), 7⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, Flags.addResult, stepEffect, add]
  · change step ⟨.bin .test .q (.mem {base := some .rdi, index := some .rcx, disp := 72}) (.imm 64), 9⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Scale.toVal, stepEffect, test]
  · exact ShellSize.X86_64.conditional_branch s .e 36 2 running
  · change step ⟨.imulr .q .rax (.mem {base := some .rdi, disp := 1352}) none, 8⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, imul_low, multiplied, stepEffect]
  · change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, Flags.addResult, stepEffect, add]
  · exact ShellSize.X86_64.mul_immediate s .rax .rax 64 4 running
  · change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1360}), 7⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, Flags.addResult, stepEffect, add]
  · change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rax}), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, Scale.toVal, stepEffect, load]
  · change step ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Regs.get, stepEffect, shr, show Flags.shiftCount .q 3#8 = 3 by decide]
  · change step ⟨.bin .and .d (.reg .rax) (.imm 3), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, stepEffect, mask]
  · exact ShellAddress.X86_64.jump s 2 2 running
  · exact ShellSize.X86_64.zero_reg32 s .rax 2 running
  · simpa [stepEffect] using ShellSize.X86_64.mov_store s .rax .rdx 0 3 running
  · exact ShellSize.X86_64.zero_reg32 s .rax 2 running
  · change step ⟨.ret, 1⟩ s = stepEffect s 19
    by_cases target : canonical (s.mem.readSize .q s.regs.rsp) = true
    · simp only [stepEffect, target, if_true]
      exact return_step s running target
    · simp only [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked, Op.lockable,
        Bool.false_or, Bool.or_false, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Cpu.readMem, Regs.get, target, Option.isSome_none,
        if_false, stepEffect]

end Libp2p.PartialFlags.X86_64
