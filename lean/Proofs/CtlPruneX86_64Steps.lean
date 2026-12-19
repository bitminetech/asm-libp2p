import Proofs.CtlPruneX86_64Effects
namespace Libp2p.CtlPrune.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site0 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[0]! s = effect 0 s := by
    have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site1 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[1]! s = effect 1 s := by
    have op : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site2 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[2]! s = effect 2 s := by
    have op : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site3 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[3]! s = effect 3 s := by
    have op : instructions[3]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site4 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[4]! s = effect 4 s := by
    have op : instructions[4]! = ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site5 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[5]! s = effect 5 s := by
    have op : instructions[5]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdi), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site6 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[6]! s = effect 6 s := by
    have op : instructions[6]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site7 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[7]! s = effect 7 s := by
    have op : instructions[7]! = ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 18446744073709551615), 9⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.mov .q (.reg .r9) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.bin .and .q (.reg .rdi) (.imm 18446744073709551608), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.bin .and .q (.reg .r9) (.imm 7), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r9), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-56091)) = true)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.call (.rel (-56091)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 138) = true)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.jcc .ne (138), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 120}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.lea .q .r10 {base := some .rdi, index := some .r9}, 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r10), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site31 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 88}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site32 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 96}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site33 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[33]! s = effect 33 s := by
    have op : instructions[33]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 104}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site34 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[34]! s = effect 34 s := by
    have op : instructions[34]! = ⟨.bin .cmp .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site35 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 29) = true)
    : X86.step instructions[35]! s = effect 35 s := by
    have op : instructions[35]! = ⟨.jcc .ne (29), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site36 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[36]! s = effect 36 s := by
    have op : instructions[36]! = ⟨.bin .cmp .q (.reg .r9) (.imm 2), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site37 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-115)) = true)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.jcc .ne (-115), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site38 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .r10), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 112}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r10), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-138)) = true)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.jmp (.rel (-138)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site43 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.bin .cmp .q (.reg .r8) (.imm 3), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + (-148)) = true)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.jcc .ne (-148), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site45 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[45]! s = effect 45 s := by
    have op : instructions[45]! = ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site46 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + (-157)) = true)
    : X86.step instructions[46]! s = effect 46 s := by
    have op : instructions[46]! = ⟨.jcc .ne (-157), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site47 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[47]! s = effect 47 s := by
    have op : instructions[47]! = ⟨.bin .cmp .q (.reg .r10) (.imm 86400), 7⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site48 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 7) = true)
    : X86.step instructions[48]! s = effect 48 s := by
    have op : instructions[48]! = ⟨.jcc .b (7), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site49 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[49]! s = effect 49 s := by
    have op : instructions[49]! = ⟨.mov .q (.reg .r10) (.imm 86400), 7⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site50 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.mov .q (.reg .r9) (.imm 1000), 7⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.imulr .q .r10 (.reg .r9) none, 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site52 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r10), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site53 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-194)) = true)
    : X86.step instructions[53]! s = effect 53 s := by
    have op : instructions[53]! = ⟨.jmp (.rel (-194)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site54 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[54]! s = effect 54 s := by
    have op : instructions[54]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 64}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site55 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[55]! s = effect 55 s := by
    have op : instructions[55]! = ⟨.bin .cmp .q (.reg .r8) (.imm 257), 7⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site56 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 163) = true)
    : X86.step instructions[56]! s = effect 56 s := by
    have op : instructions[56]! = ⟨.jcc .ae (163), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site57 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[57]! s = effect 57 s := by
    have op : instructions[57]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site58 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[58]! s = effect 58 s := by
    have op : instructions[58]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site59 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[59]! s = effect 59 s := by
    have op : instructions[59]! = ⟨.mov .q (.reg .r10) (.mem {base := some .r10, disp := 16}), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site60 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[60]! s = effect 60 s := by
    have op : instructions[60]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site61 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[61]! s = effect 61 s := by
    have op : instructions[61]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site62 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[62]! s = effect 62 s := by
    have op : instructions[62]! = ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site63 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 130) = true)
    : X86.step instructions[63]! s = effect 63 s := by
    have op : instructions[63]! = ⟨.jcc .e (130), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site64 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[64]! s = effect 64 s := by
    have op : instructions[64]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site65 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[65]! s = effect 65 s := by
    have op : instructions[65]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site66 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 41) = true)
    : X86.step instructions[66]! s = effect 66 s := by
    have op : instructions[66]! = ⟨.jcc .e (41), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site67 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[67]! s = effect 67 s := by
    have op : instructions[67]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site68 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[68]! s = effect 68 s := by
    have op : instructions[68]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site69 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 32) = true)
    : X86.step instructions[69]! s = effect 69 s := by
    have op : instructions[69]! = ⟨.jcc .ne (32), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site70 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[70]! s = effect 70 s := by
    have op : instructions[70]! = ⟨.lea .q .rdx {base := some .rsi, disp := 32}, 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site71 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[71]! s = effect 71 s := by
    have op : instructions[71]! = ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site72 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[72]! s = effect 72 s := by
    have op : instructions[72]! = ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site73 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 38) = true)
    : X86.step instructions[73]! s = effect 73 s := by
    have op : instructions[73]! = ⟨.jcc .e (38), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site74 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[74]! s = effect 74 s := by
    have op : instructions[74]! = ⟨.movx .zero .d .b .rax (.mem {base := some .r9, index := some .rcx}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site75 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[75]! s = effect 75 s := by
    have op : instructions[75]! = ⟨.movx .zero .d .b .r11 (.mem {base := some .rdx, index := some .rcx}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site76 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[76]! s = effect 76 s := by
    have op : instructions[76]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site77 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 6) = true)
    : X86.step instructions[77]! s = effect 77 s := by
    have op : instructions[77]! = ⟨.jcc .ne (6), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site78 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[78]! s = effect 78 s := by
    have op : instructions[78]! = ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site79 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-26)) = true)
    : X86.step instructions[79]! s = effect 79 s := by
    have op : instructions[79]! = ⟨.jmp (.rel (-26)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site80 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[80]! s = effect 80 s := by
    have op : instructions[80]! = ⟨.bin .add .q (.reg .rdi) (.imm 64), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site81 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[81]! s = effect 81 s := by
    have op : instructions[81]! = ⟨.bin .add .q (.reg .rsi) (.imm 456), 7⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site82 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[82]! s = effect 82 s := by
    have op : instructions[82]! = ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site83 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-75)) = true)
    : X86.step instructions[83]! s = effect 83 s := by
    have op : instructions[83]! = ⟨.jmp (.rel (-75)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site84 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[84]! s = effect 84 s := by
    have op : instructions[84]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site85 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[85]! s = effect 85 s := by
    have op : instructions[85]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site86 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[86]! s = effect 86 s := by
    have op : instructions[86]! = ⟨.bin .and .q (.reg .rax) (.imm 2), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site87 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 18) = true)
    : X86.step instructions[87]! s = effect 87 s := by
    have op : instructions[87]! = ⟨.jcc .e (18), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site88 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[88]! s = effect 88 s := by
    have op : instructions[88]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site89 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[89]! s = effect 89 s := by
    have op : instructions[89]! = ⟨.bin .add .q (.reg .rdx) (.imm 32), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site90 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[90]! s = effect 90 s := by
    have op : instructions[90]! = ⟨.lea .q .rcx {base := some .rdx, disp := 8}, 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site91 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-76729)) = true)
    : X86.step instructions[91]! s = effect 91 s := by
    have op : instructions[91]! = ⟨.call (.rel (-76729)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site92 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[92]! s = effect 92 s := by
    have op : instructions[92]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site93 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[93]! s = effect 93 s := by
    have op : instructions[93]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site94 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[94]! s = effect 94 s := by
    have op : instructions[94]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 32}), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site95 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[95]! s = effect 95 s := by
    have op : instructions[95]! = ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site96 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[96]! s = effect 96 s := by
    have op : instructions[96]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site97 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[97]! s = effect 97 s := by
    have op : instructions[97]! = ⟨.bin .cmp .q (.reg .rdx) (.reg .rsi), 3⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site98 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 4) = true)
    : X86.step instructions[98]! s = effect 98 s := by
    have op : instructions[98]! = ⟨.jcc .ae (4), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site99 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[99]! s = effect 99 s := by
    have op : instructions[99]! = ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rsi), 4⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site100 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[100]! s = effect 100 s := by
    have op : instructions[100]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site101 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[101]! s = effect 101 s := by
    have op : instructions[101]! = ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site102 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[102]! s = effect 102 s := by
    have op : instructions[102]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_ctl_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 20 => s.rip + 5 + (-56091)
  | 23 => s.rip + 6 + 138
  | 35 => s.rip + 2 + 29
  | 37 => s.rip + 2 + (-115)
  | 42 => s.rip + 5 + (-138)
  | 44 => s.rip + 6 + (-148)
  | 46 => s.rip + 6 + (-157)
  | 48 => s.rip + 2 + 7
  | 53 => s.rip + 5 + (-194)
  | 56 => s.rip + 6 + 163
  | 63 => s.rip + 6 + 130
  | 66 => s.rip + 2 + 41
  | 69 => s.rip + 2 + 32
  | 73 => s.rip + 2 + 38
  | 77 => s.rip + 2 + 6
  | 79 => s.rip + 2 + (-26)
  | 83 => s.rip + 2 + (-75)
  | 87 => s.rip + 2 + 18
  | 91 => s.rip + 5 + (-76729)
  | 98 => s.rip + 2 + 4
  | _ => 0

theorem instructionEffect (i : Fin 103) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [20, 23, 35, 37, 42, 44, 46, 48, 53, 56, 63, 66, 69, 73, 77, 79, 83, 87, 91, 98] → canonical (destination i.val s) = true)
    (returning : i.val = 102 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site17 s running
  · exact site18 s running
  · exact site19 s running
  · exact site20 s running (reserve (by decide))
  · exact site21 s running
  · exact site22 s running
  · exact site23 s running (reserve (by decide))
  · exact site24 s running
  · exact site25 s running
  · exact site26 s running
  · exact site27 s running
  · exact site28 s running
  · exact site29 s running
  · exact site30 s running
  · exact site31 s running
  · exact site32 s running
  · exact site33 s running
  · exact site34 s running
  · exact site35 s running (reserve (by decide))
  · exact site36 s running
  · exact site37 s running (reserve (by decide))
  · exact site38 s running
  · exact site39 s running
  · exact site40 s running
  · exact site41 s running
  · exact site42 s running (reserve (by decide))
  · exact site43 s running
  · exact site44 s running (reserve (by decide))
  · exact site45 s running
  · exact site46 s running (reserve (by decide))
  · exact site47 s running
  · exact site48 s running (reserve (by decide))
  · exact site49 s running
  · exact site50 s running
  · exact site51 s running
  · exact site52 s running
  · exact site53 s running (reserve (by decide))
  · exact site54 s running
  · exact site55 s running
  · exact site56 s running (reserve (by decide))
  · exact site57 s running
  · exact site58 s running
  · exact site59 s running
  · exact site60 s running
  · exact site61 s running
  · exact site62 s running
  · exact site63 s running (reserve (by decide))
  · exact site64 s running
  · exact site65 s running
  · exact site66 s running (reserve (by decide))
  · exact site67 s running
  · exact site68 s running
  · exact site69 s running (reserve (by decide))
  · exact site70 s running
  · exact site71 s running
  · exact site72 s running
  · exact site73 s running (reserve (by decide))
  · exact site74 s running
  · exact site75 s running
  · exact site76 s running
  · exact site77 s running (reserve (by decide))
  · exact site78 s running
  · exact site79 s running (reserve (by decide))
  · exact site80 s running
  · exact site81 s running
  · exact site82 s running
  · exact site83 s running (reserve (by decide))
  · exact site84 s running
  · exact site85 s running
  · exact site86 s running
  · exact site87 s running (reserve (by decide))
  · exact site88 s running
  · exact site89 s running
  · exact site90 s running
  · exact site91 s running (reserve (by decide))
  · exact site92 s running
  · exact site93 s running
  · exact site94 s running
  · exact site95 s running
  · exact site96 s running
  · exact site97 s running
  · exact site98 s running (reserve (by decide))
  · exact site99 s running
  · exact site100 s running
  · exact site101 s running
  · exact site102 s running (returning rfl)

end Libp2p.CtlPrune.X86_64
