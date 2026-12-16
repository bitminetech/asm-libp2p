import Proofs.StreamProposeX86_64Effects
namespace Libp2p.StreamPropose.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
theorem instructionEffect (i : Fin 26) (s : Cpu) (running : s.ms = none)
    (selecting : i.val = 11 → canonical (s.rip + 5 - 936) = true)
    (queue : i.val = 16 → canonical (s.rip + 5 - 613) = true)
    (app : i.val = 23 → canonical (s.rip + 5 - 519) = true)
    (returning : i.val = 25 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ := rfl
    change step instructions[0]! s = effect 0 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[1]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl
    change step instructions[1]! s = effect 1 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ := rfl
    change step instructions[2]! s = effect 2 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[3]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩ := rfl
    change step instructions[3]! s = effect 3 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[4]! = ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩ := rfl
    change step instructions[4]! s = effect 4 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[5]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 288}), 7⟩ := rfl
    change step instructions[5]! s = effect 5 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[6]! = ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := rfl
    change step instructions[6]! s = effect 6 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[7]! = ⟨.jcc .ne (55), 2⟩ := rfl
    change step instructions[7]! s = effect 7 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[8]! = ⟨.lea .q .rsi {base := some .rax, disp := 304}, 7⟩ := rfl
    change step instructions[8]! s = effect 8 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[9]! = ⟨.lea .q .rdi {base := some .rdi, disp := 520}, 7⟩ := rfl
    change step instructions[9]! s = effect 9 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[10]! = ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩ := rfl
    change step instructions[10]! s = effect 10 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[11]! = ⟨.call (.rel (-936)), 5⟩ := rfl
    change step instructions[11]! s = effect 11 s
    rw [op]
    have passed := selecting rfl
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc] at passed
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[12]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    change step instructions[12]! s = effect 12 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[13]! = ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 15), 9⟩ := rfl
    change step instructions[13]! s = effect 13 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[14]! = ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl
    change step instructions[14]! s = effect 14 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[15]! = ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩ := rfl
    change step instructions[15]! s = effect 15 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[16]! = ⟨.call (.rel (-613)), 5⟩ := rfl
    change step instructions[16]! s = effect 16 s
    rw [op]
    have passed := queue rfl
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc] at passed
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[17]! = ⟨.jmp (.rel (32)), 2⟩ := rfl
    change step instructions[17]! s = effect 17 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[18]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 304}), 7⟩ := rfl
    change step instructions[18]! s = effect 18 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[19]! = ⟨.imulr .q .rdx (.reg .rdx) (some 136), 7⟩ := rfl
    change step instructions[19]! s = effect 19 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[20]! = ⟨.bin .add .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl
    change step instructions[20]! s = effect 20 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[21]! = ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx), 5⟩ := rfl
    change step instructions[21]! s = effect 21 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[22]! = ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl
    change step instructions[22]! s = effect 22 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[23]! = ⟨.call (.rel (-519)), 5⟩ := rfl
    change step instructions[23]! s = effect 23 s
    rw [op]
    have passed := app rfl
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc] at passed
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[24]! = ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ := rfl
    change step instructions[24]! s = effect 24 s
    rw [op]
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
  · have op : instructions[25]! = ⟨.ret, 1⟩ := rfl
    change step instructions[25]! s = effect 25 s
    rw [op]
    have passed := returning rfl
    check_stream_propose_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.StreamPropose.X86_64
