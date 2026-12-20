import Proofs.RpcPartialX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcPartial.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site144 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[144]! s = effect 144 s := by
    have op : instructions[144]! = ⟨.bin .or .q (.reg .r8) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site145 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[145]! s = effect 145 s := by
    have op : instructions[145]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site146 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 253) = true)
    : X86.step instructions[146]! s = effect 146 s := by
    have op : instructions[146]! = ⟨.jcc .e (253), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site147 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[147]! s = effect 147 s := by
    have op : instructions[147]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site148 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[148]! s = effect 148 s := by
    have op : instructions[148]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site149 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[149]! s = effect 149 s := by
    have op : instructions[149]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site150 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[150]! s = effect 150 s := by
    have op : instructions[150]! = ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site151 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[151]! s = effect 151 s := by
    have op : instructions[151]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site152 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[152]! s = effect 152 s := by
    have op : instructions[152]! = ⟨.mov .q (.mem {base := some .rsp, disp := 488}) (.reg .r8), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site153 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[153]! s = effect 153 s := by
    have op : instructions[153]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 128}), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site154 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[154]! s = effect 154 s := by
    have op : instructions[154]! = ⟨.bin .add .q (.reg .r8) (.imm 95), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site155 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[155]! s = effect 155 s := by
    have op : instructions[155]! = ⟨.bin .and .q (.reg .r8) (.imm 18446744073709551608), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site156 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[156]! s = effect 156 s := by
    have op : instructions[156]! = ⟨.mov .q (.mem {base := some .rsp, disp := 472}) (.reg .r8), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site157 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[157]! s = effect 157 s := by
    have op : instructions[157]! = ⟨.mov .q (.reg .r10) (.imm 20), 7⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site158 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[158]! s = effect 158 s := by
    have op : instructions[158]! = ⟨.mov .q (.mem {base := some .rsp, disp := 480}) (.reg .r10), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site159 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[159]! s = effect 159 s := by
    have op : instructions[159]! = ⟨.lea .q .rsi {base := some .rsp, disp := 472}, 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site160 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-122116)) = true)
    : X86.step instructions[160]! s = effect 160 s := by
    have op : instructions[160]! = ⟨.call (.rel (-122116)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site161 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[161]! s = effect 161 s := by
    have op : instructions[161]! = ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site162 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 186) = true)
    : X86.step instructions[162]! s = effect 162 s := by
    have op : instructions[162]! = ⟨.jcc .ne (186), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site163 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[163]! s = effect 163 s := by
    have op : instructions[163]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 488}), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site164 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[164]! s = effect 164 s := by
    have op : instructions[164]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site165 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[165]! s = effect 165 s := by
    have op : instructions[165]! = ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site166 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[166]! s = effect 166 s := by
    have op : instructions[166]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 136}), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site167 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[167]! s = effect 167 s := by
    have op : instructions[167]! = ⟨.mov .q (.mem {base := some .r8, disp := 24}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site168 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[168]! s = effect 168 s := by
    have op : instructions[168]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 128}), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site169 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[169]! s = effect 169 s := by
    have op : instructions[169]! = ⟨.mov .q (.mem {base := some .r8, disp := 32}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site170 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[170]! s = effect 170 s := by
    have op : instructions[170]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site171 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[171]! s = effect 171 s := by
    have op : instructions[171]! = ⟨.mov .q (.mem {base := some .r8, disp := 40}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site172 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[172]! s = effect 172 s := by
    have op : instructions[172]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site173 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[173]! s = effect 173 s := by
    have op : instructions[173]! = ⟨.mov .q (.mem {base := some .r8, disp := 48}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site174 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[174]! s = effect 174 s := by
    have op : instructions[174]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 112}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site175 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[175]! s = effect 175 s := by
    have op : instructions[175]! = ⟨.mov .q (.mem {base := some .r8, disp := 64}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site176 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[176]! s = effect 176 s := by
    have op : instructions[176]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site177 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 9) = true)
    : X86.step instructions[177]! s = effect 177 s := by
    have op : instructions[177]! = ⟨.jcc .e (9), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site178 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[178]! s = effect 178 s := by
    have op : instructions[178]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 104}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site179 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[179]! s = effect 179 s := by
    have op : instructions[179]! = ⟨.mov .q (.mem {base := some .r8, disp := 56}) (.reg .r11), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect4 (i : Fin 205) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [7, 18, 46, 49, 51, 61, 67, 69, 71, 73, 76, 79, 82, 85, 88, 91, 93, 105, 109, 113, 116, 139, 146, 160, 162, 177, 183, 196, 198] → canonical (destination i.val s) = true)
    (returning : i.val = 204 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 144 ≤ i.val ∧ i.val < 180) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site144 s running
  · exact site145 s running
  · exact site146 s running (reserve (by decide))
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
  · exact site160 s running (reserve (by decide))
  · exact site161 s running
  · exact site162 s running (reserve (by decide))
  · exact site163 s running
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
  · exact site174 s running
  · exact site175 s running
  · exact site176 s running
  · exact site177 s running (reserve (by decide))
  · exact site178 s running
  · exact site179 s running

end Libp2p.RpcPartial.X86_64
