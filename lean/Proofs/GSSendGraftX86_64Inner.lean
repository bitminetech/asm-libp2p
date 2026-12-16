import Proofs.GSSendGraftX86_64Effects
namespace Libp2p.GSSendGraft.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site50 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.bin .or .q (.reg .rax) (.imm 128), 6⟩ := rfl
    change step instructions[50]! s = effect 50 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rax), 2⟩ := rfl
    change step instructions[51]! s = effect 51 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect]

theorem site52 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[52]! s = effect 52 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site53 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[53]! s = effect 53 s := by
    have op : instructions[53]! = ⟨.shift .shr .q (.reg .rcx) (.imm8 7), 4⟩ := rfl
    change step instructions[53]! s = effect 53 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site54 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[54]! s = effect 54 s := by
    have op : instructions[54]! = ⟨.jmp (.rel (-30)), 2⟩ := rfl
    change step instructions[54]! s = effect 54 s
    rw [op]
    check_gs_send_graft_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem site55 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[55]! s = effect 55 s := by
    have op : instructions[55]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩ := rfl
    change step instructions[55]! s = effect 55 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect]

theorem site56 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[56]! s = effect 56 s := by
    have op : instructions[56]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[56]! s = effect 56 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site57 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[57]! s = effect 57 s := by
    have op : instructions[57]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 48}), 4⟩ := rfl
    change step instructions[57]! s = effect 57 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site58 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[58]! s = effect 58 s := by
    have op : instructions[58]! = ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ := rfl
    change step instructions[58]! s = effect 58 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site59 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[59]! s = effect 59 s := by
    have op : instructions[59]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 16}), 4⟩ := rfl
    change step instructions[59]! s = effect 59 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site60 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[60]! s = effect 60 s := by
    have op : instructions[60]! = ⟨.bin .add .q (.reg .rcx) (.imm 32), 4⟩ := rfl
    change step instructions[60]! s = effect 60 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site61 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[61]! s = effect 61 s := by
    have op : instructions[61]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    change step instructions[61]! s = effect 61 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site62 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[62]! s = effect 62 s := by
    have op : instructions[62]! = ⟨.jcc .e (21), 2⟩ := rfl
    change step instructions[62]! s = effect 62 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site63 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[63]! s = effect 63 s := by
    have op : instructions[63]! = ⟨.movx .zero .d .b .r8 (.mem {base := some .rcx}), 4⟩ := rfl
    change step instructions[63]! s = effect 63 s
    rw [op]
    have trunc : ∀ x : BitVec 8, Value.trunc .b (x.setWidth 64) = x.setWidth 64 := by decide +kernel
    simp [step,Cpu.stopped,running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,
      Ea.addr,Ea.offset,Regs.get,Scale.toVal,Value.zext,Mem.readSize,Mem.readN,Size.bytes,trunc,effect]

theorem site64 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[64]! s = effect 64 s := by
    have op : instructions[64]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .r8), 3⟩ := rfl
    change step instructions[64]! s = effect 64 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect]

theorem site65 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[65]! s = effect 65 s := by
    have op : instructions[65]! = ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    change step instructions[65]! s = effect 65 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site66 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[66]! s = effect 66 s := by
    have op : instructions[66]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[66]! s = effect 66 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site67 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[67]! s = effect 67 s := by
    have op : instructions[67]! = ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩ := rfl
    change step instructions[67]! s = effect 67 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site68 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[68]! s = effect 68 s := by
    have op : instructions[68]! = ⟨.jmp (.rel (-26)), 2⟩ := rfl
    change step instructions[68]! s = effect 68 s
    rw [op]
    check_gs_send_graft_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem site69 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[69]! s = effect 69 s := by
    have op : instructions[69]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩ := rfl
    change step instructions[69]! s = effect 69 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site70 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[70]! s = effect 70 s := by
    have op : instructions[70]! = ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rcx), 4⟩ := rfl
    change step instructions[70]! s = effect 70 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site71 (s : Cpu) (running : s.ms = none) (release : canonical (s.rip + 5 - 1546) = true)
    : X86.step instructions[71]! s = effect 71 s := by
    have op : instructions[71]! = ⟨.call (.rel (-1546)), 5⟩ := rfl
    change step instructions[71]! s = effect 71 s
    rw [op]
    have passed := release
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc] at passed
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site72 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[72]! s = effect 72 s := by
    have op : instructions[72]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    change step instructions[72]! s = effect 72 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site73 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[73]! s = effect 73 s := by
    have op : instructions[73]! = ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ := rfl
    change step instructions[73]! s = effect 73 s
    rw [op]
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site74 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[74]! s = effect 74 s := by
    have op : instructions[74]! = ⟨.ret, 1⟩ := rfl
    change step instructions[74]! s = effect 74 s
    rw [op]
    have passed := returning
    check_gs_send_graft_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GSSendGraft.X86_64
