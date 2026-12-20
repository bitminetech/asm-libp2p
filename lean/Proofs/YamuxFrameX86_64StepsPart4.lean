import Proofs.YamuxFrameX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site144 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[144]! s = effect 144 s := by
    have op : instructions[144]! = ⟨.mov .q (.mem {base := some .rsp, disp := 176}) (.reg .r10), 8⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site145 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[145]! s = effect 145 s := by
    have op : instructions[145]! = ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 1544}), 7⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site146 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[146]! s = effect 146 s := by
    have op : instructions[146]! = ⟨.mov .q (.mem {base := some .rsp, disp := 184}) (.reg .r10), 8⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site147 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[147]! s = effect 147 s := by
    have op : instructions[147]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rcx, disp := 24}), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site148 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[148]! s = effect 148 s := by
    have op : instructions[148]! = ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .r10), 8⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site149 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[149]! s = effect 149 s := by
    have op : instructions[149]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rcx, disp := 96}), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site150 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[150]! s = effect 150 s := by
    have op : instructions[150]! = ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .r10), 8⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site151 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[151]! s = effect 151 s := by
    have op : instructions[151]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rcx, disp := 104}), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site152 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[152]! s = effect 152 s := by
    have op : instructions[152]! = ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.reg .r10), 8⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site153 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[153]! s = effect 153 s := by
    have op : instructions[153]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rcx}), 3⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site154 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[154]! s = effect 154 s := by
    have op : instructions[154]! = ⟨.shift .shl .q (.reg .r10) (.imm8 32), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site155 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[155]! s = effect 155 s := by
    have op : instructions[155]! = ⟨.shift .shr .q (.reg .r10) (.imm8 32), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site156 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[156]! s = effect 156 s := by
    have op : instructions[156]! = ⟨.mov .q (.mem {base := some .rsp, disp := 152}) (.reg .r10), 8⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site157 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[157]! s = effect 157 s := by
    have op : instructions[157]! = ⟨.mov .q (.reg .r10) (.imm 18446744073709551615), 7⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site158 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[158]! s = effect 158 s := by
    have op : instructions[158]! = ⟨.mov .q (.mem {base := some .rsp, disp := 192}) (.reg .r10), 8⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site159 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[159]! s = effect 159 s := by
    have op : instructions[159]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rcx, disp := 120}), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site160 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[160]! s = effect 160 s := by
    have op : instructions[160]! = ⟨.mov .q (.mem {base := some .rsp, disp := 168}) (.reg .r11), 8⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site161 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[161]! s = effect 161 s := by
    have op : instructions[161]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1312}), 7⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site162 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[162]! s = effect 162 s := by
    have op : instructions[162]! = ⟨.bin .cmp .q (.reg .r11) (.imm 18446744073709551615), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site163 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 23) = true)
    : X86.step instructions[163]! s = effect 163 s := by
    have op : instructions[163]! = ⟨.jcc .e (23), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site164 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[164]! s = effect 164 s := by
    have op : instructions[164]! = ⟨.mov .q (.reg .r10) (.imm 368), 7⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site165 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[165]! s = effect 165 s := by
    have op : instructions[165]! = ⟨.imulr .q .r11 (.reg .r10) none, 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site166 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[166]! s = effect 166 s := by
    have op : instructions[166]! = ⟨.bin .add .q (.reg .r11) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site167 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[167]! s = effect 167 s := by
    have op : instructions[167]! = ⟨.bin .add .q (.reg .r11) (.imm 112), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site168 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[168]! s = effect 168 s := by
    have op : instructions[168]! = ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r11), 5⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site169 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[169]! s = effect 169 s := by
    have op : instructions[169]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rcx, disp := 112}), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site170 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[170]! s = effect 170 s := by
    have op : instructions[170]! = ⟨.mov .q (.mem {base := some .rsp, disp := 160}) (.reg .r11), 8⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site171 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[171]! s = effect 171 s := by
    have op : instructions[171]! = ⟨.mov .q (.reg .r10) (.imm 0), 7⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site172 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[172]! s = effect 172 s := by
    have op : instructions[172]! = ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .r10), 5⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site173 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[173]! s = effect 173 s := by
    have op : instructions[173]! = ⟨.bin .cmp .q (.reg .r11) (.imm 18446744073709551615), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site174 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 23) = true)
    : X86.step instructions[174]! s = effect 174 s := by
    have op : instructions[174]! = ⟨.jcc .e (23), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site175 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[175]! s = effect 175 s := by
    have op : instructions[175]! = ⟨.mov .q (.reg .r10) (.imm 368), 7⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site176 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[176]! s = effect 176 s := by
    have op : instructions[176]! = ⟨.imulr .q .r11 (.reg .r10) none, 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site177 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[177]! s = effect 177 s := by
    have op : instructions[177]! = ⟨.bin .add .q (.reg .r11) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site178 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[178]! s = effect 178 s := by
    have op : instructions[178]! = ⟨.bin .add .q (.reg .r11) (.imm 120), 4⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site179 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[179]! s = effect 179 s := by
    have op : instructions[179]! = ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .r11), 5⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect4 (i : Fin 262) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [12, 65, 67, 70, 80, 83, 90, 93, 104, 107, 108, 111, 112, 132, 163, 174, 185, 188, 203, 204, 209, 212, 216, 219, 221, 223, 229, 236, 238, 244, 253, 258] → canonical (destination i.val s) = true)
    (returning : i.val = 261 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 144 ≤ i.val ∧ i.val < 180) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site144 s running
  · exact site145 s running
  · exact site146 s running
  · exact site147 s running
  · exact site148 s running
  · exact site149 s running
  · exact site150 s running
  · exact site151 s running
  · exact site152 s running
  · exact site153 s running
  · exact site154 s running
  · exact site155 s running
  · exact site156 s running
  · exact site157 s running
  · exact site158 s running
  · exact site159 s running
  · exact site160 s running
  · exact site161 s running
  · exact site162 s running
  · exact site163 s running (reserve (by decide))
  · exact site164 s running
  · exact site165 s running
  · exact site166 s running
  · exact site167 s running
  · exact site168 s running
  · exact site169 s running
  · exact site170 s running
  · exact site171 s running
  · exact site172 s running
  · exact site173 s running
  · exact site174 s running (reserve (by decide))
  · exact site175 s running
  · exact site176 s running
  · exact site177 s running
  · exact site178 s running
  · exact site179 s running

end Libp2p.YamuxFrame.X86_64
