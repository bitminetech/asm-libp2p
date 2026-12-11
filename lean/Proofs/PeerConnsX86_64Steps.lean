import Models.PeerConnsX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellEntryX86_64

namespace Libp2p.PeerConns.X86_64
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

def stepEffectWith (back : Val) (s : Cpu) (i : Nat) : Cpu :=
  match i with
  | 0 => load s .rax (s.regs.rdi + 1296) 7
  | 1 => load s .rcx (s.regs.rdi + 1304) 7
  | 2 => load s .r8 s.regs.rsi 3
  | 3 => zero s .r9 3
  | 4 =>
    let (af, next) := s.undefBit
    (next.setFlags (Flags.logic .q s.regs.rcx af s.flags)).setRip (s.rip + 3)
  | 5 => branch s .e 28
  | 6 => cmp s .d (s.mem.readSize .d (s.regs.rdi + s.regs.rax + 4)) (Value.trunc .d 6) 5
  | 7 => branch s .ne 10
  | 8 => cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rdi + s.regs.rax + 16)) 5
  | 9 => branch s .ne 3
  | 10 => ((s.setFlags (Flags.inc .q s.regs.r9 s.flags)).setReg .q .r9 (s.regs.r9 + 1)).setRip (s.rip + 3)
  | 11 =>
    ((s.setFlags (Flags.add .q s.regs.rax 1680 s.flags)).setReg .q .rax (s.regs.rax + 1680)).setRip (s.rip + 6)
  | 12 =>
    ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx - 1)).setRip (s.rip + 3)
  | 13 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + back)
  | 14 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.r9} : Cpu).setRip (s.rip + 3)
  | 15 => zero s .rax 2
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")

abbrev stepEffect := stepEffectWith backDelta

private theorem backEffect (s : Cpu) (back : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel back), 2⟩ s = stepEffectWith back s 13 :=
  ShellAddress.X86_64.jump s back 2 running

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2500
set_option maxHeartbeats 300000

private theorem site0 (s : Cpu) (running : s.ms = none) :
    step instructions[0]! s = stepEffect s 0 := by
  have op : instructions[0]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1296}), 7⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  rfl

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  have op : instructions[1]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 1304}), 7⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  rfl

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  have op : instructions[2]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  exact congrArg (fun a => (s.setReg .q .r8 (s.mem.readSize .q a)).setRip (s.rip + 3))
    (BitVec.add_zero s.regs.rsi)

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  have op : instructions[3]! = ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  have op : instructions[4]! = ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.test_zero _ _ _ running]
  rfl

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  have op : instructions[5]! = ⟨.jcc .e 28, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  have op : instructions[6]! = ⟨.bin .cmp .d (.mem {base := some .rdi, index := some .rax, disp := 4}) (.imm 6), 5⟩ := rfl
  rw [op]
  change _ = cmp s .d (s.mem.readSize .d (s.regs.rdi + s.regs.rax + 4))
    (Value.trunc .d 6) 5
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Scale.toVal, cmp, BitVec.add_assoc]

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  have op : instructions[7]! = ⟨.jcc .ne 10, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, index := some .rax, disp := 16}), 5⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rdi + s.regs.rax + 16)) 5
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Regs.get, Scale.toVal, cmp, BitVec.add_assoc]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have op : instructions[9]! = ⟨.jcc .ne 3, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  change step ⟨.un .inc .q (.reg .r9), 3⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, stepEffectWith, Flags.addResult]

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  have op : instructions[11]! = ⟨.bin .add .q (.reg .rax) (.imm 1680), 6⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_imm _ _ _ _ running]
  rfl

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  have op : instructions[12]! = ⟨.un .dec .q (.reg .rcx), 3⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx
    (s.regs.rcx - 1)).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.subResult]

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  have op : instructions[13]! = ⟨.jmp (.rel backDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (backEffect s backDelta running)

private theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_store _ _ _ _ _ running]
  exact congrArg (fun a => ({s with mem := s.mem.writeSize .q a s.regs.r9} : Cpu).setRip (s.rip + 3))
    (BitVec.add_zero s.regs.rdx)

private theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = stepEffect s 15 := by
  have op : instructions[15]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

private theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = stepEffect s 16 := by
  have op : instructions[16]! = ⟨.ret, 1⟩ := rfl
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

theorem instruction_effect (i : Fin 17) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site14 s running
  · exact site15 s running
  · exact site16 s running

end Libp2p.PeerConns.X86_64
