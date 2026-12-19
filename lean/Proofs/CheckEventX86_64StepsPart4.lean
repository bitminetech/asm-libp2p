import Proofs.CheckEventX86_64Scalar
namespace Libp2p.CheckEvent.X86_64
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option linter.unusedSimpArgs false

theorem site144 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 117) = true)
    : X86.step instructions[144]! s = effect 144 s := by
    have op : instructions[144]! = ⟨.jcc .ne (117), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site145 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[145]! s = effect 145 s := by
    have op : instructions[145]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 72), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site146 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 710) = true)
    : X86.step instructions[146]! s = effect 146 s := by
    have op : instructions[146]! = ⟨.jcc .b (710), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site147 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[147]! s = effect 147 s := by
    have op : instructions[147]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site148 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[148]! s = effect 148 s := by
    have op : instructions[148]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site149 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 696) = true)
    : X86.step instructions[149]! s = effect 149 s := by
    have op : instructions[149]! = ⟨.jcc .b (696), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site150 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[150]! s = effect 150 s := by
    have op : instructions[150]! = ⟨.bin .cmp .q (.reg .rax) (.imm 33), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site151 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 686) = true)
    : X86.step instructions[151]! s = effect 151 s := by
    have op : instructions[151]! = ⟨.jcc .ae (686), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site152 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[152]! s = effect 152 s := by
    have op : instructions[152]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 56}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site153 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[153]! s = effect 153 s := by
    have op : instructions[153]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site154 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 672) = true)
    : X86.step instructions[154]! s = effect 154 s := by
    have op : instructions[154]! = ⟨.jcc .b (672), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site155 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[155]! s = effect 155 s := by
    have op : instructions[155]! = ⟨.bin .cmp .q (.reg .rax) (.imm 257), 6⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site156 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 660) = true)
    : X86.step instructions[156]! s = effect 156 s := by
    have op : instructions[156]! = ⟨.jcc .ae (660), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site157 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[157]! s = effect 157 s := by
    have op : instructions[157]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site158 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[158]! s = effect 158 s := by
    have op : instructions[158]! = ⟨.bin .sub .q (.reg .r9) (.imm 72), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site159 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[159]! s = effect 159 s := by
    have op : instructions[159]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site160 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 644) = true)
    : X86.step instructions[160]! s = effect 160 s := by
    have op : instructions[160]! = ⟨.jcc .b (644), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site161 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[161]! s = effect 161 s := by
    have op : instructions[161]! = ⟨.bin .sub .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site162 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[162]! s = effect 162 s := by
    have op : instructions[162]! = ⟨.bin .and .q (.reg .r9) (.imm 18446744073709551608), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site163 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[163]! s = effect 163 s := by
    have op : instructions[163]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rdx, disp := 696}), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site164 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[164]! s = effect 164 s := by
    have op : instructions[164]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 64}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site165 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[165]! s = effect 165 s := by
    have op : instructions[165]! = ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site166 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 617) = true)
    : X86.step instructions[166]! s = effect 166 s := by
    have op : instructions[166]! = ⟨.jcc .b (617), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site167 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[167]! s = effect 167 s := by
    have op : instructions[167]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site168 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 608) = true)
    : X86.step instructions[168]! s = effect 168 s := by
    have op : instructions[168]! = ⟨.jcc .b (608), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site169 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 610) = true)
    : X86.step instructions[169]! s = effect 169 s := by
    have op : instructions[169]! = ⟨.jmp (.rel (610)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site170 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[170]! s = effect 170 s := by
    have op : instructions[170]! = ⟨.bin .cmp .q (.reg .r8) (.imm 16), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site171 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 39) = true)
    : X86.step instructions[171]! s = effect 171 s := by
    have op : instructions[171]! = ⟨.jcc .ne (39), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site172 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[172]! s = effect 172 s := by
    have op : instructions[172]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 64), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site173 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 587) = true)
    : X86.step instructions[173]! s = effect 173 s := by
    have op : instructions[173]! = ⟨.jcc .b (587), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site174 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[174]! s = effect 174 s := by
    have op : instructions[174]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site175 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[175]! s = effect 175 s := by
    have op : instructions[175]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site176 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 573) = true)
    : X86.step instructions[176]! s = effect 176 s := by
    have op : instructions[176]! = ⟨.jcc .b (573), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site177 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[177]! s = effect 177 s := by
    have op : instructions[177]! = ⟨.bin .cmp .q (.reg .rax) (.imm 33), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site178 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 563) = true)
    : X86.step instructions[178]! s = effect 178 s := by
    have op : instructions[178]! = ⟨.jcc .ae (563), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site179 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 565) = true)
    : X86.step instructions[179]! s = effect 179 s := by
    have op : instructions[179]! = ⟨.jmp (.rel (565)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect4 (i : Fin 323) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [3, 6, 8, 12, 15, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 37, 38, 40, 42, 43, 45, 47, 48, 50, 52, 55, 58, 60, 63, 64, 66, 67, 69, 71, 74, 76, 82, 85, 87, 92, 96, 101, 102, 104, 106, 111, 112, 114, 115, 117, 118, 120, 123, 125, 129, 130, 132, 135, 137, 141, 142, 144, 146, 149, 151, 154, 156, 160, 166, 168, 169, 171, 173, 176, 178, 179, 181, 183, 186, 188, 189, 191, 193, 194, 196, 198, 201, 203, 207, 208, 210, 212, 215, 217, 220, 223, 225, 229, 230, 232, 235, 237, 241, 242, 244, 246, 249, 251, 255, 261, 263, 268, 270, 275, 277, 278, 280, 282, 285, 287, 290, 292, 296, 297, 299, 301, 304, 306, 309, 313, 314, 316, 318, 320] → canonical (destination i.val s) = true)
    (returning : i.val = 322 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 144 ≤ i.val ∧ i.val < 180) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site144 s running (reserve (by decide))
  · exact site145 s running
  · exact site146 s running (reserve (by decide))
  · exact site147 s running
  · exact site148 s running
  · exact site149 s running (reserve (by decide))
  · exact site150 s running
  · exact site151 s running (reserve (by decide))
  · exact site152 s running
  · exact site153 s running
  · exact site154 s running (reserve (by decide))
  · exact site155 s running
  · exact site156 s running (reserve (by decide))
  · exact site157 s running
  · exact site158 s running
  · exact site159 s running
  · exact site160 s running (reserve (by decide))
  · exact site161 s running
  · exact site162 s running
  · exact site163 s running
  · exact site164 s running
  · exact site165 s running
  · exact site166 s running (reserve (by decide))
  · exact site167 s running
  · exact site168 s running (reserve (by decide))
  · exact site169 s running (reserve (by decide))
  · exact site170 s running
  · exact site171 s running (reserve (by decide))
  · exact site172 s running
  · exact site173 s running (reserve (by decide))
  · exact site174 s running
  · exact site175 s running
  · exact site176 s running (reserve (by decide))
  · exact site177 s running
  · exact site178 s running (reserve (by decide))
  · exact site179 s running (reserve (by decide))

end Libp2p.CheckEvent.X86_64
