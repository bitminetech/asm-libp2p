import Proofs.PBBytesX86_64Effects
namespace Libp2p.PBBytes.X86_64
open X86
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  have op : instructions[0]! = ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have op : instructions[1]! = ⟨.bin .add .q (.reg .rdx) (.mem {base := some .rdi, disp := 24}), 4⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have op : instructions[2]! = ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have op : instructions[3]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  have op : instructions[4]! = ⟨.shift .shl .q (.reg .rax) (.imm8 3), 4⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have op : instructions[5]! = ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have op : instructions[6]! = ⟨.bin .cmp .q (.reg .rax) (.imm 128), 6⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have op : instructions[7]! = ⟨.jcc .b 22, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have op : instructions[8]! = ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have op : instructions[9]! = ⟨.bin .or .q (.reg .r9) (.imm 128), 7⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have op : instructions[10]! = ⟨.mov .b (.mem {base := some .r8}) (.reg .r9), 3⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect, effectWith]

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have op : instructions[11]! = ⟨.un .inc .q (.reg .r8), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have op : instructions[12]! = ⟨.shift .shr .q (.reg .rax) (.imm8 7), 4⟩ := rfl
  rw [op]
  check_pb_bytes_step

private theorem back13 (s : Cpu) (v w : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel v), 2⟩ s = effectWith v w 13 s :=
  ShellAddress.X86_64.jump s v 2 running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have op : instructions[13]! = ⟨.jmp (.rel (-30)), 2⟩ := rfl
  rw [op]
  exact back13 s (-30) (-23) running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  have op : instructions[14]! = ⟨.mov .b (.mem {base := some .r8}) (.reg .rax), 3⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect, effectWith]

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  have op : instructions[15]! = ⟨.un .inc .q (.reg .r8), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  have op : instructions[16]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  have op : instructions[17]! = ⟨.bin .cmp .q (.reg .rax) (.imm 128), 6⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  have op : instructions[18]! = ⟨.jcc .b 22, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  have op : instructions[19]! = ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

end Libp2p.PBBytes.X86_64
