import Proofs.FanoutListX86_64Effects
namespace Libp2p.FanoutList.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site0 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[0]! s = effect 0 s := by
    have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site1 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[1]! s = effect 1 s := by
    have op : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site2 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[2]! s = effect 2 s := by
    have op : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site3 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[3]! s = effect 3 s := by
    have op : instructions[3]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site4 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[4]! s = effect 4 s := by
    have op : instructions[4]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site5 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[5]! s = effect 5 s := by
    have op : instructions[5]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site6 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[6]! s = effect 6 s := by
    have op : instructions[6]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r9), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site7 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[7]! s = effect 7 s := by
    have op : instructions[7]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 16}), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 40}), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.mov .q (.mem {base := some .r8, disp := 304}) (.reg .rax), 7⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 296}), 7⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 142) = true)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.jcc .ne (142), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.imm 0), 8⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-3850)) = true)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.call (.rel (-3850)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 0), 9⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-67268)) = true)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.call (.rel (-67268)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site31 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site32 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site33 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[33]! s = effect 33 s := by
    have op : instructions[33]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site34 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 3) = true)
    : X86.step instructions[34]! s = effect 34 s := by
    have op : instructions[34]! = ⟨.jcc .ae (3), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site35 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[35]! s = effect 35 s := by
    have op : instructions[35]! = ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site36 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[36]! s = effect 36 s := by
    have op : instructions[36]! = ⟨.mov .q (.mem {base := some .r8, disp := 296}) (.reg .r9), 7⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site37 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 8}), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site38 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 27) = true)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.jcc .ae (27), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.mov .d (.reg .r10) (.mem {base := some .rcx, index := some .rax, scale := .s4}), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.imulr .q .r10 (.reg .r8) none, 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site43 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.bin .add .q (.reg .r10) (.reg .rsi), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.mov .q (.reg .r11) (.mem {base := some .r10}), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site45 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[45]! s = effect 45 s := by
    have op : instructions[45]! = ⟨.bin .or .q (.reg .r11) (.imm 4), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site46 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[46]! s = effect 46 s := by
    have op : instructions[46]! = ⟨.mov .q (.mem {base := some .r10}) (.reg .r11), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site47 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[47]! s = effect 47 s := by
    have op : instructions[47]! = ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site48 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-32)) = true)
    : X86.step instructions[48]! s = effect 48 s := by
    have op : instructions[48]! = ⟨.jmp (.rel (-32)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site49 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[49]! s = effect 49 s := by
    have op : instructions[49]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site50 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.imm 4), 8⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site52 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.mov .q (.reg .rax) (.imm 18442240474082181120), 10⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site53 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[53]! s = effect 53 s := by
    have op : instructions[53]! = ⟨.mov .q (.mem {base := some .rdx, disp := 32}) (.reg .rax), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site54 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-4014)) = true)
    : X86.step instructions[54]! s = effect 54 s := by
    have op : instructions[54]! = ⟨.call (.rel (-4014)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site55 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[55]! s = effect 55 s := by
    have op : instructions[55]! = ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site56 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[56]! s = effect 56 s := by
    have op : instructions[56]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_fanout_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 15 => s.rip + 6 + 142
  | 17 => s.rip + 5 + (-3850)
  | 25 => s.rip + 5 + (-67268)
  | 34 => s.rip + 2 + 3
  | 40 => s.rip + 2 + 27
  | 48 => s.rip + 2 + (-32)
  | 54 => s.rip + 5 + (-4014)
  | _ => 0

theorem instructionEffect (i : Fin 57) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [15, 17, 25, 34, 40, 48, 54] → canonical (destination i.val s) = true)
    (returning : i.val = 56 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site15 s running (reserve (by decide))
  · exact site16 s running
  · exact site17 s running (reserve (by decide))
  · exact site18 s running
  · exact site19 s running
  · exact site20 s running
  · exact site21 s running
  · exact site22 s running
  · exact site23 s running
  · exact site24 s running
  · exact site25 s running (reserve (by decide))
  · exact site26 s running
  · exact site27 s running
  · exact site28 s running
  · exact site29 s running
  · exact site30 s running
  · exact site31 s running
  · exact site32 s running
  · exact site33 s running
  · exact site34 s running (reserve (by decide))
  · exact site35 s running
  · exact site36 s running
  · exact site37 s running
  · exact site38 s running
  · exact site39 s running
  · exact site40 s running (reserve (by decide))
  · exact site41 s running
  · exact site42 s running
  · exact site43 s running
  · exact site44 s running
  · exact site45 s running
  · exact site46 s running
  · exact site47 s running
  · exact site48 s running (reserve (by decide))
  · exact site49 s running
  · exact site50 s running
  · exact site51 s running
  · exact site52 s running
  · exact site53 s running
  · exact site54 s running (reserve (by decide))
  · exact site55 s running
  · exact site56 s running (returning rfl)

end Libp2p.FanoutList.X86_64
