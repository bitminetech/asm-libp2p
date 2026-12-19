import Proofs.CheckEventX86_64Scalar
namespace Libp2p.CheckEvent.X86_64
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option linter.unusedSimpArgs false

theorem site36 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[36]! s = effect 36 s := by
    have op : instructions[36]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site37 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1188) = true)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.jcc .b (1188), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site38 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 1190) = true)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.jmp (.rel (1190)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.bin .cmp .q (.reg .r8) (.imm 5), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 15) = true)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.jcc .ne (15), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1167) = true)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.jcc .b (1167), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site43 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 1169) = true)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.jmp (.rel (1169)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.bin .cmp .q (.reg .r8) (.imm 6), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site45 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 15) = true)
    : X86.step instructions[45]! s = effect 45 s := by
    have op : instructions[45]! = ⟨.jcc .ne (15), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site46 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[46]! s = effect 46 s := by
    have op : instructions[46]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site47 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1146) = true)
    : X86.step instructions[47]! s = effect 47 s := by
    have op : instructions[47]! = ⟨.jcc .b (1146), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site48 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 1148) = true)
    : X86.step instructions[48]! s = effect 48 s := by
    have op : instructions[48]! = ⟨.jmp (.rel (1148)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site49 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[49]! s = effect 49 s := by
    have op : instructions[49]! = ⟨.bin .cmp .q (.reg .r8) (.imm 7), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site50 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 69) = true)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.jcc .ne (69), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 128), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site52 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1122) = true)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.jcc .b (1122), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site53 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[53]! s = effect 53 s := by
    have op : instructions[53]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 56}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site54 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[54]! s = effect 54 s := by
    have op : instructions[54]! = ⟨.bin .cmp .q (.reg .rax) (.imm 49), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site55 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1108) = true)
    : X86.step instructions[55]! s = effect 55 s := by
    have op : instructions[55]! = ⟨.jcc .ae (1108), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site56 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[56]! s = effect 56 s := by
    have op : instructions[56]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 112}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site57 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[57]! s = effect 57 s := by
    have op : instructions[57]! = ⟨.bin .cmp .q (.reg .rax) (.imm 2), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site58 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1094) = true)
    : X86.step instructions[58]! s = effect 58 s := by
    have op : instructions[58]! = ⟨.jcc .ae (1094), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site59 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[59]! s = effect 59 s := by
    have op : instructions[59]! = ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site60 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 17) = true)
    : X86.step instructions[60]! s = effect 60 s := by
    have op : instructions[60]! = ⟨.jcc .e (17), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site61 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[61]! s = effect 61 s := by
    have op : instructions[61]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 1520}), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site62 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[62]! s = effect 62 s := by
    have op : instructions[62]! = ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site63 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1071) = true)
    : X86.step instructions[63]! s = effect 63 s := by
    have op : instructions[63]! = ⟨.jcc .e (1071), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site64 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 1080) = true)
    : X86.step instructions[64]! s = effect 64 s := by
    have op : instructions[64]! = ⟨.jmp (.rel (1080)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site65 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[65]! s = effect 65 s := by
    have op : instructions[65]! = ⟨.bin .cmp .q (.reg .r8) (.imm 8), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site66 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 5) = true)
    : X86.step instructions[66]! s = effect 66 s := by
    have op : instructions[66]! = ⟨.jcc .ne (5), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site67 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 1062) = true)
    : X86.step instructions[67]! s = effect 67 s := by
    have op : instructions[67]! = ⟨.jmp (.rel (1062)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site68 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[68]! s = effect 68 s := by
    have op : instructions[68]! = ⟨.bin .cmp .q (.reg .r8) (.imm 9), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site69 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 150) = true)
    : X86.step instructions[69]! s = effect 69 s := by
    have op : instructions[69]! = ⟨.jcc .ne (150), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site70 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[70]! s = effect 70 s := by
    have op : instructions[70]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 40), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site71 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1035) = true)
    : X86.step instructions[71]! s = effect 71 s := by
    have op : instructions[71]! = ⟨.jcc .b (1035), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect1 (i : Fin 323) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [3, 6, 8, 12, 15, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 37, 38, 40, 42, 43, 45, 47, 48, 50, 52, 55, 58, 60, 63, 64, 66, 67, 69, 71, 74, 76, 82, 85, 87, 92, 96, 101, 102, 104, 106, 111, 112, 114, 115, 117, 118, 120, 123, 125, 129, 130, 132, 135, 137, 141, 142, 144, 146, 149, 151, 154, 156, 160, 166, 168, 169, 171, 173, 176, 178, 179, 181, 183, 186, 188, 189, 191, 193, 194, 196, 198, 201, 203, 207, 208, 210, 212, 215, 217, 220, 223, 225, 229, 230, 232, 235, 237, 241, 242, 244, 246, 249, 251, 255, 261, 263, 268, 270, 275, 277, 278, 280, 282, 285, 287, 290, 292, 296, 297, 299, 301, 304, 306, 309, 313, 314, 316, 318, 320] → canonical (destination i.val s) = true)
    (returning : i.val = 322 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 36 ≤ i.val ∧ i.val < 72) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site36 s running
  · exact site37 s running (reserve (by decide))
  · exact site38 s running (reserve (by decide))
  · exact site39 s running
  · exact site40 s running (reserve (by decide))
  · exact site41 s running
  · exact site42 s running (reserve (by decide))
  · exact site43 s running (reserve (by decide))
  · exact site44 s running
  · exact site45 s running (reserve (by decide))
  · exact site46 s running
  · exact site47 s running (reserve (by decide))
  · exact site48 s running (reserve (by decide))
  · exact site49 s running
  · exact site50 s running (reserve (by decide))
  · exact site51 s running
  · exact site52 s running (reserve (by decide))
  · exact site53 s running
  · exact site54 s running
  · exact site55 s running (reserve (by decide))
  · exact site56 s running
  · exact site57 s running
  · exact site58 s running (reserve (by decide))
  · exact site59 s running
  · exact site60 s running (reserve (by decide))
  · exact site61 s running
  · exact site62 s running
  · exact site63 s running (reserve (by decide))
  · exact site64 s running (reserve (by decide))
  · exact site65 s running
  · exact site66 s running (reserve (by decide))
  · exact site67 s running (reserve (by decide))
  · exact site68 s running
  · exact site69 s running (reserve (by decide))
  · exact site70 s running
  · exact site71 s running (reserve (by decide))

end Libp2p.CheckEvent.X86_64
