import Proofs.GSPushX86_64Effects
namespace Libp2p.GSPush.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
theorem instructionEffect (i : Fin 41) (s : Cpu) (running : s.ms = none)
    (release : i.val = 38 → canonical (s.rip + 5 - 53160) = true)
    (returning : i.val = 40 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ := rfl
    change step instructions[0]! s = effect 0 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[1]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    change step instructions[1]! s = effect 1 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[2]! = ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩ := rfl
    change step instructions[2]! s = effect 2 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[3]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩ := rfl
    change step instructions[3]! s = effect 3 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[4]! = ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩ := rfl
    change step instructions[4]! s = effect 4 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[5]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    change step instructions[5]! s = effect 5 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[6]! = ⟨.jcc .ne (115), 2⟩ := rfl
    change step instructions[6]! s = effect 6 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[7]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 72}), 4⟩ := rfl
    change step instructions[7]! s = effect 7 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[8]! = ⟨.bin .test .q (.reg .rcx) (.imm 2), 7⟩ := rfl
    change step instructions[8]! s = effect 8 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[9]! = ⟨.jcc .e (102), 2⟩ := rfl
    change step instructions[9]! s = effect 9 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[10]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 80}), 4⟩ := rfl
    change step instructions[10]! s = effect 10 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[11]! = ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩ := rfl
    change step instructions[11]! s = effect 11 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[12]! = ⟨.jcc .e (92), 2⟩ := rfl
    change step instructions[12]! s = effect 12 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[13]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1312}), 7⟩ := rfl
    change step instructions[13]! s = effect 13 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[14]! = ⟨.imulr .q .rcx (.reg .rcx) (some 368), 7⟩ := rfl
    change step instructions[14]! s = effect 14 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[15]! = ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
    change step instructions[15]! s = effect 15 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[16]! = ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩ := rfl
    change step instructions[16]! s = effect 16 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[17]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 104}), 4⟩ := rfl
    change step instructions[17]! s = effect 17 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[18]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 720}), 7⟩ := rfl
    change step instructions[18]! s = effect 18 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[19]! = ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl
    change step instructions[19]! s = effect 19 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[20]! = ⟨.jcc .a (56), 2⟩ := rfl
    change step instructions[20]! s = effect 20 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[21]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩ := rfl
    change step instructions[21]! s = effect 21 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[22]! = ⟨.lea .q .r8 {base := some .rdi, index := some .rdx}, 4⟩ := rfl
    change step instructions[22]! s = effect 22 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[23]! = ⟨.mov .q (.reg .r8) (.mem {base := some .r8, disp := 8}), 4⟩ := rfl
    change step instructions[23]! s = effect 23 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[24]! = ⟨.bin .add .q (.reg .rcx) (.reg .r8), 3⟩ := rfl
    change step instructions[24]! s = effect 24 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[25]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rax, disp := 96}), 4⟩ := rfl
    change step instructions[25]! s = effect 25 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[26]! = ⟨.bin .cmp .q (.reg .r9) (.imm (-1)), 4⟩ := rfl
    change step instructions[26]! s = effect 26 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[27]! = ⟨.jcc .e (5), 2⟩ := rfl
    change step instructions[27]! s = effect 27 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[28]! = ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩ := rfl
    change step instructions[28]! s = effect 28 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[29]! = ⟨.jmp (.rel (4)), 2⟩ := rfl
    change step instructions[29]! s = effect 29 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[30]! = ⟨.lea .q .r9 {base := some .rax, disp := 88}, 4⟩ := rfl
    change step instructions[30]! s = effect 30 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[31]! = ⟨.mov .q (.mem {base := some .r9}) (.reg .rdx), 3⟩ := rfl
    change step instructions[31]! s = effect 31 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[32]! = ⟨.mov .q (.mem {base := some .rax, disp := 96}) (.reg .rdx), 4⟩ := rfl
    change step instructions[32]! s = effect 32 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[33]! = ⟨.mov .q (.mem {base := some .rax, disp := 104}) (.reg .rcx), 4⟩ := rfl
    change step instructions[33]! s = effect 33 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[34]! = ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 1), 8⟩ := rfl
    change step instructions[34]! s = effect 34 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[35]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    change step instructions[35]! s = effect 35 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[36]! = ⟨.jmp (.rel (13)), 2⟩ := rfl
    change step instructions[36]! s = effect 36 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[37]! = ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 0), 8⟩ := rfl
    change step instructions[37]! s = effect 37 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[38]! = ⟨.call (.rel (-53160)), 5⟩ := rfl
    change step instructions[38]! s = effect 38 s
    rw [op]
    have passed := release rfl
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc] at passed
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[39]! = ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ := rfl
    change step instructions[39]! s = effect 39 s
    rw [op]
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[40]! = ⟨.ret, 1⟩ := rfl
    change step instructions[40]! s = effect 40 s
    rw [op]
    have passed := returning rfl
    check_gs_push_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GSPush.X86_64
