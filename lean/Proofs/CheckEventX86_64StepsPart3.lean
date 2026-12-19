import Proofs.CheckEventX86_64Scalar
namespace Libp2p.CheckEvent.X86_64
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option linter.unusedSimpArgs false

theorem site108 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[108]! s = effect 108 s := by
    have op : instructions[108]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site109 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[109]! s = effect 109 s := by
    have op : instructions[109]! = ⟨.bin .sub .q (.reg .r9) (.imm 32), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site110 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[110]! s = effect 110 s := by
    have op : instructions[110]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site111 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 859) = true)
    : X86.step instructions[111]! s = effect 111 s := by
    have op : instructions[111]! = ⟨.jcc .b (859), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site112 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 861) = true)
    : X86.step instructions[112]! s = effect 112 s := by
    have op : instructions[112]! = ⟨.jmp (.rel (861)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site113 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[113]! s = effect 113 s := by
    have op : instructions[113]! = ⟨.bin .cmp .q (.reg .r8) (.imm 11), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site114 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 5) = true)
    : X86.step instructions[114]! s = effect 114 s := by
    have op : instructions[114]! = ⟨.jcc .ne (5), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site115 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 850) = true)
    : X86.step instructions[115]! s = effect 115 s := by
    have op : instructions[115]! = ⟨.jmp (.rel (850)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site116 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[116]! s = effect 116 s := by
    have op : instructions[116]! = ⟨.bin .cmp .q (.reg .r8) (.imm 12), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site117 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 5) = true)
    : X86.step instructions[117]! s = effect 117 s := by
    have op : instructions[117]! = ⟨.jcc .ne (5), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site118 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 839) = true)
    : X86.step instructions[118]! s = effect 118 s := by
    have op : instructions[118]! = ⟨.jmp (.rel (839)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site119 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[119]! s = effect 119 s := by
    have op : instructions[119]! = ⟨.bin .cmp .q (.reg .r8) (.imm 13), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site120 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 47) = true)
    : X86.step instructions[120]! s = effect 120 s := by
    have op : instructions[120]! = ⟨.jcc .ne (47), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site121 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[121]! s = effect 121 s := by
    have op : instructions[121]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site122 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[122]! s = effect 122 s := by
    have op : instructions[122]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site123 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 812) = true)
    : X86.step instructions[123]! s = effect 123 s := by
    have op : instructions[123]! = ⟨.jcc .b (812), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site124 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[124]! s = effect 124 s := by
    have op : instructions[124]! = ⟨.bin .cmp .q (.reg .rax) (.imm 257), 6⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site125 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 800) = true)
    : X86.step instructions[125]! s = effect 125 s := by
    have op : instructions[125]! = ⟨.jcc .ae (800), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site126 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[126]! s = effect 126 s := by
    have op : instructions[126]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site127 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[127]! s = effect 127 s := by
    have op : instructions[127]! = ⟨.bin .sub .q (.reg .r9) (.imm 24), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site128 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[128]! s = effect 128 s := by
    have op : instructions[128]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site129 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 784) = true)
    : X86.step instructions[129]! s = effect 129 s := by
    have op : instructions[129]! = ⟨.jcc .b (784), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site130 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 786) = true)
    : X86.step instructions[130]! s = effect 130 s := by
    have op : instructions[130]! = ⟨.jmp (.rel (786)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site131 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[131]! s = effect 131 s := by
    have op : instructions[131]! = ⟨.bin .cmp .q (.reg .r8) (.imm 14), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site132 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 47) = true)
    : X86.step instructions[132]! s = effect 132 s := by
    have op : instructions[132]! = ⟨.jcc .ne (47), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site133 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[133]! s = effect 133 s := by
    have op : instructions[133]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site134 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[134]! s = effect 134 s := by
    have op : instructions[134]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site135 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 759) = true)
    : X86.step instructions[135]! s = effect 135 s := by
    have op : instructions[135]! = ⟨.jcc .b (759), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site136 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[136]! s = effect 136 s := by
    have op : instructions[136]! = ⟨.bin .cmp .q (.reg .rax) (.imm 257), 6⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site137 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 747) = true)
    : X86.step instructions[137]! s = effect 137 s := by
    have op : instructions[137]! = ⟨.jcc .ae (747), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site138 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[138]! s = effect 138 s := by
    have op : instructions[138]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site139 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[139]! s = effect 139 s := by
    have op : instructions[139]! = ⟨.bin .sub .q (.reg .r9) (.imm 24), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site140 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[140]! s = effect 140 s := by
    have op : instructions[140]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site141 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 731) = true)
    : X86.step instructions[141]! s = effect 141 s := by
    have op : instructions[141]! = ⟨.jcc .b (731), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site142 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 733) = true)
    : X86.step instructions[142]! s = effect 142 s := by
    have op : instructions[142]! = ⟨.jmp (.rel (733)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site143 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[143]! s = effect 143 s := by
    have op : instructions[143]! = ⟨.bin .cmp .q (.reg .r8) (.imm 15), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect3 (i : Fin 323) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [3, 6, 8, 12, 15, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 37, 38, 40, 42, 43, 45, 47, 48, 50, 52, 55, 58, 60, 63, 64, 66, 67, 69, 71, 74, 76, 82, 85, 87, 92, 96, 101, 102, 104, 106, 111, 112, 114, 115, 117, 118, 120, 123, 125, 129, 130, 132, 135, 137, 141, 142, 144, 146, 149, 151, 154, 156, 160, 166, 168, 169, 171, 173, 176, 178, 179, 181, 183, 186, 188, 189, 191, 193, 194, 196, 198, 201, 203, 207, 208, 210, 212, 215, 217, 220, 223, 225, 229, 230, 232, 235, 237, 241, 242, 244, 246, 249, 251, 255, 261, 263, 268, 270, 275, 277, 278, 280, 282, 285, 287, 290, 292, 296, 297, 299, 301, 304, 306, 309, 313, 314, 316, 318, 320] → canonical (destination i.val s) = true)
    (returning : i.val = 322 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 108 ≤ i.val ∧ i.val < 144) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site108 s running
  · exact site109 s running
  · exact site110 s running
  · exact site111 s running (reserve (by decide))
  · exact site112 s running (reserve (by decide))
  · exact site113 s running
  · exact site114 s running (reserve (by decide))
  · exact site115 s running (reserve (by decide))
  · exact site116 s running
  · exact site117 s running (reserve (by decide))
  · exact site118 s running (reserve (by decide))
  · exact site119 s running
  · exact site120 s running (reserve (by decide))
  · exact site121 s running
  · exact site122 s running
  · exact site123 s running (reserve (by decide))
  · exact site124 s running
  · exact site125 s running (reserve (by decide))
  · exact site126 s running
  · exact site127 s running
  · exact site128 s running
  · exact site129 s running (reserve (by decide))
  · exact site130 s running (reserve (by decide))
  · exact site131 s running
  · exact site132 s running (reserve (by decide))
  · exact site133 s running
  · exact site134 s running
  · exact site135 s running (reserve (by decide))
  · exact site136 s running
  · exact site137 s running (reserve (by decide))
  · exact site138 s running
  · exact site139 s running
  · exact site140 s running
  · exact site141 s running (reserve (by decide))
  · exact site142 s running (reserve (by decide))
  · exact site143 s running

end Libp2p.CheckEvent.X86_64
