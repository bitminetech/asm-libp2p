import Models.SeenDeliveredX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import X86.Theorems

namespace Libp2p.SeenDelivered.X86_64
open X86

def load (s : Cpu) (target : GPR) (address : Val) (len : Nat) : Cpu :=
  (s.setReg .q target (s.mem.readSize .q address)).setRip (s.rip + BitVec.ofNat 64 len)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if cc.eval s.flags then s.setRipChecked (s.rip + 2#64 + delta) else s.setRip (s.rip + 2#64)

def zero (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0 af s.flags)).setReg .d reg 0).setRip (s.rip + BitVec.ofNat 64 len)

def putOutput (s : Cpu) (value : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q s.regs.rdx value} : Cpu).setRip (s.rip + 7)

def stepEffectWith (delta : Val) (s : Cpu) : Nat → Cpu
  | 0 => load s .rcx (s.regs.rdi + 8) 4
  | 1 => load s .rdi s.regs.rdi 3
  | 2 =>
    let (af, next) := s.undefBit
    (next.setFlags (Flags.logic .q s.regs.rcx af s.flags)).setRip (s.rip + 3)
  | 3 => branch s .e 26
  | 4 => (s.setReg .d .rax (Value.zext .w (s.mem.readSize .w s.regs.rsi))).setRip (s.rip + 3)
  | 5 => cmp s .q s.regs.rax s.regs.rdi 3
  | 6 => branch s .e 9
  | 7 =>
    ((s.setFlags (Flags.add .q s.regs.rsi 2 s.flags)).setReg .q .rsi (s.regs.rsi + 2)).setRip (s.rip + 4)
  | 8 =>
    ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx - 1)).setRip (s.rip + 3)
  | 9 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + delta)
  | 10 => putOutput s 1
  | 11 => s.setRipChecked (s.rip + 2 + 7)
  | 12 => putOutput s 0
  | 13 => zero s .rax 2
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")

abbrev stepEffect := stepEffectWith loopDelta

private theorem loop_effect (s : Cpu) (delta : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel delta), 2⟩ s = stepEffectWith delta s 9 :=
  ShellAddress.X86_64.jump s delta 2 running

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000

private theorem decrement_effect (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.un .dec .q (.reg .rcx), 3⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx
    (s.regs.rcx - 1)).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.subResult]

private theorem return_effect (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.ret, 1⟩ := rfl
  rw [op]
  change _ =
    if canonical (s.mem.readSize .q s.regs.rsp)
    then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")
  by_cases target : canonical (s.mem.readSize .q s.regs.rsp) = true
  · rw [if_pos target]
    exact ShellSize.X86_64.return_step s running target
  · simp only [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Bool.false_or, Bool.or_false, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Cpu.readMem, Regs.get, target, Option.isSome_none, if_false]

private theorem effect0 (s : Cpu) (running : s.ms = none) :
    step instructions[0]! s = stepEffect s 0 := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 8}), 4⟩ s = _
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  rfl

private theorem effect1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩ s = _
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  exact congrArg (fun a => (s.setReg .q .rdi (s.mem.readSize .q a)).setRip (s.rip + 3))
    (BitVec.add_zero s.regs.rdi)

private theorem effect2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  change step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s = _
  rw [ShellSize.X86_64.test_zero _ _ _ running]
  rfl

private theorem effect3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  change step ⟨.jcc .e 26, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem effect4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  change step ⟨.movx .zero .d .w .rax (.mem {base := some .rsi}), 3⟩ s = _
  rw [step_movx_memsrc _ _ _ _ _ (show Live s from running) rfl]
  simp only [Ea.addr, Ea.offset, Regs.get, Cpu.readMem, Bool.false_eq_true, if_false]
  have atSlot : s.regs.rsi + 0#64 + 0#64 = s.regs.rsi := by simp
  change (s.setReg .d .rax (Value.zext .w (s.mem.readSize .w (s.regs.rsi + 0 + 0)))).setRip
    (s.rip + 3) = _
  change _ = stepEffect s 4
  simp only [show (0 : Val) = 0#64 from rfl, atSlot]
  rfl

private theorem effect5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .rdi), 3⟩ s = _
  rw [step_cmp_reg_reg _ _ _ (show Live s from running)]
  simp only [Cpu.getReg, Regs.get, Bool.false_eq_true, if_false, Value.trunc_q]
  rfl

private theorem effect6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  change step ⟨.jcc .e 9, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem effect7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  change step ⟨.bin .add .q (.reg .rsi) (.imm 2), 4⟩ s = _
  rw [ShellSize.X86_64.add_imm _ _ _ _ running]
  rfl

private theorem effect8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  exact decrement_effect s running

private theorem effect9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have opcode : instructions[9]! = ⟨.jmp (.rel loopDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) opcode).trans (loop_effect s loopDelta running)

private theorem effect10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  change step ⟨.mov .q (.mem {base := some .rdx}) (.imm 1), 7⟩ s = putOutput s 1
  simp only [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Operand.locked, wellFormed2, Operand.isMem, Bool.false_and, Bool.false_or,
    Bool.not_false, Bool.false_eq_true, Option.isSome_none, if_false,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset, Regs.get,
    putOutput, Bool.and_false, Bool.not_true, Value.trunc_q]
  have atOutput : s.regs.rdx + 0#64 + 0#64 = s.regs.rdx := by simp
  simp only [show (0 : Val) = 0#64 from rfl, atOutput]
  rfl

private theorem effect11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  exact ShellAddress.X86_64.jump s 7 2 running

private theorem effect12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  change step ⟨.mov .q (.mem {base := some .rdx}) (.imm 0), 7⟩ s = putOutput s 0
  simp only [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Operand.locked, wellFormed2, Operand.isMem, Bool.false_and, Bool.false_or,
    Bool.not_false, Bool.false_eq_true, Option.isSome_none, if_false,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset, Regs.get,
    putOutput, Bool.and_false, Bool.not_true, Value.trunc_q]
  have atOutput : s.regs.rdx + 0#64 + 0#64 = s.regs.rdx := by simp
  simp only [show (0 : Val) = 0#64 from rfl, atOutput]
  rfl

private theorem effect13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

private theorem effect14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  exact return_effect s running

theorem instruction_effect (i : Fin 15) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
    i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact effect0 s running
  · exact effect1 s running
  · exact effect2 s running
  · exact effect3 s running
  · exact effect4 s running
  · exact effect5 s running
  · exact effect6 s running
  · exact effect7 s running
  · exact effect8 s running
  · exact effect9 s running
  · exact effect10 s running
  · exact effect11 s running
  · exact effect12 s running
  · exact effect13 s running
  · exact effect14 s running

end Libp2p.SeenDelivered.X86_64
