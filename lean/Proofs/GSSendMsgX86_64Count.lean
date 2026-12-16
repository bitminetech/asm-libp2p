import Proofs.GSSendMsgX86_64Effects
namespace Libp2p.GSSendMsg.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site0 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[0]! s = effect 0 s := by
    have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ := rfl
    change step instructions[0]! s = effect 0 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site1 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[1]! s = effect 1 s := by
    have op : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ := rfl
    change step instructions[1]! s = effect 1 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site2 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[2]! s = effect 2 s := by
    have op : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ := rfl
    change step instructions[2]! s = effect 2 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site3 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[3]! s = effect 3 s := by
    have op : instructions[3]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 48}), 4⟩ := rfl
    change step instructions[3]! s = effect 3 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site4 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[4]! s = effect 4 s := by
    have op : instructions[4]! = ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ := rfl
    change step instructions[4]! s = effect 4 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site5 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[5]! s = effect 5 s := by
    have op : instructions[5]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := 16}), 4⟩ := rfl
    change step instructions[5]! s = effect 5 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site6 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[6]! s = effect 6 s := by
    have op : instructions[6]! = ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl
    change step instructions[6]! s = effect 6 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site7 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[7]! s = effect 7 s := by
    have op : instructions[7]! = ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    change step instructions[7]! s = effect 7 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    change step instructions[8]! s = effect 8 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ := rfl
    change step instructions[9]! s = effect 9 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ := rfl
    change step instructions[10]! s = effect 10 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.jcc .ne (-13), 2⟩ := rfl
    change step instructions[11]! s = effect 11 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 56}), 4⟩ := rfl
    change step instructions[12]! s = effect 12 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.bin .add .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl
    change step instructions[13]! s = effect 13 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    change step instructions[14]! s = effect 14 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    change step instructions[15]! s = effect 15 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ := rfl
    change step instructions[16]! s = effect 16 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ := rfl
    change step instructions[17]! s = effect 17 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.jcc .ne (-13), 2⟩ := rfl
    change step instructions[18]! s = effect 18 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rcx), 4⟩ := rfl
    change step instructions[19]! s = effect 19 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.mov .d (.reg .rdx) (.imm 2), 5⟩ := rfl
    change step instructions[20]! s = effect 20 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rdx), 4⟩ := rfl
    change step instructions[21]! s = effect 21 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site22 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 56186) = true)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.call (.rel (56186)), 5⟩ := rfl
    change step instructions[22]! s = effect 22 s
    rw [op]
    have passed := reserve
    simp [BitVec.add_assoc] at passed
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
    change step instructions[23]! s = effect 23 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    change step instructions[24]! s = effect 24 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ := rfl
    change step instructions[25]! s = effect 25 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.jcc .e (199), 6⟩ := rfl
    change step instructions[26]! s = effect 26 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    change step instructions[27]! s = effect 27 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ := rfl
    change step instructions[28]! s = effect 28 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.mov .b (.mem {base := some .rdx}) (.imm 18), 3⟩ := rfl
    change step instructions[29]! s = effect 29 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[30]! s = effect 30 s
    rw [op]
    check_gs_send_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]


end Libp2p.GSSendMsg.X86_64
