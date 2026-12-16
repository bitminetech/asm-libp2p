import Proofs.GSSendExtX86_64Effects
namespace Libp2p.GSSendExt.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
theorem instructionEffect (i : Fin 27) (s : Cpu) (running : s.ms = none)
    (reserve : i.val = 10 → canonical (s.rip + 5 + 8960) = true)
    (release : i.val = 23 → canonical (s.rip + 5 - 48177) = true)
    (returning : i.val = 26 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ := rfl
    change step instructions[0]! s = effect 0 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ := rfl
    change step instructions[1]! s = effect 1 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ := rfl
    change step instructions[2]! s = effect 2 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[3]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 1216}), 7⟩ := rfl
    change step instructions[3]! s = effect 3 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[4]! = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ := rfl
    change step instructions[4]! s = effect 4 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[5]! = ⟨.jcc .e (72), 2⟩ := rfl
    change step instructions[5]! s = effect 5 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[6]! = ⟨.mov .d (.reg .rdx) (.imm 4), 5⟩ := rfl
    change step instructions[6]! s = effect 6 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[7]! = ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rdx), 4⟩ := rfl
    change step instructions[7]! s = effect 7 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[8]! = ⟨.mov .d (.reg .rdx) (.imm 3), 5⟩ := rfl
    change step instructions[8]! s = effect 8 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[9]! = ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rdx), 4⟩ := rfl
    change step instructions[9]! s = effect 9 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[10]! = ⟨.call (.rel (8960)), 5⟩ := rfl
    change step instructions[10]! s = effect 10 s
    rw [op]
    have passed := reserve rfl
    simp [BitVec.add_assoc] at passed
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[11]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
    change step instructions[11]! s = effect 11 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[12]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    change step instructions[12]! s = effect 12 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[13]! = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ := rfl
    change step instructions[13]! s = effect 13 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[14]! = ⟨.jcc .e (35), 2⟩ := rfl
    change step instructions[14]! s = effect 14 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[15]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    change step instructions[15]! s = effect 15 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[16]! = ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ := rfl
    change step instructions[16]! s = effect 16 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[17]! = ⟨.mov .b (.mem {base := some .rdx}) (.imm 50), 3⟩ := rfl
    change step instructions[17]! s = effect 17 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect]
  · have op : instructions[18]! = ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.imm 2), 4⟩ := rfl
    change step instructions[18]! s = effect 18 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect]
  · have op : instructions[19]! = ⟨.mov .b (.mem {base := some .rdx, disp := 2}) (.imm 80), 4⟩ := rfl
    change step instructions[19]! s = effect 19 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect]
  · have op : instructions[20]! = ⟨.mov .b (.mem {base := some .rdx, disp := 3}) (.imm 1), 4⟩ := rfl
    change step instructions[20]! s = effect 20 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect]
  · have op : instructions[21]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩ := rfl
    change step instructions[21]! s = effect 21 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[22]! = ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rcx), 4⟩ := rfl
    change step instructions[22]! s = effect 22 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[23]! = ⟨.call (.rel (-48177)), 5⟩ := rfl
    change step instructions[23]! s = effect 23 s
    rw [op]
    have passed := release rfl
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc] at passed
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[24]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    change step instructions[24]! s = effect 24 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[25]! = ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ := rfl
    change step instructions[25]! s = effect 25 s
    rw [op]
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[26]! = ⟨.ret, 1⟩ := rfl
    change step instructions[26]! s = effect 26 s
    rw [op]
    have passed := returning rfl
    check_gs_send_ext_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GSSendExt.X86_64
