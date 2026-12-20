import Proofs.RpcPartialX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcPartial.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site180 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[180]! s = effect 180 s := by
    have op : instructions[180]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 96}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site181 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[181]! s = effect 181 s := by
    have op : instructions[181]! = ⟨.mov .q (.mem {base := some .r8, disp := 80}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site182 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[182]! s = effect 182 s := by
    have op : instructions[182]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site183 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 9) = true)
    : X86.step instructions[183]! s = effect 183 s := by
    have op : instructions[183]! = ⟨.jcc .e (9), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site184 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[184]! s = effect 184 s := by
    have op : instructions[184]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 88}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site185 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[185]! s = effect 185 s := by
    have op : instructions[185]! = ⟨.mov .q (.mem {base := some .r8, disp := 72}) (.reg .r11), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site186 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[186]! s = effect 186 s := by
    have op : instructions[186]! = ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site187 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[187]! s = effect 187 s := by
    have op : instructions[187]! = ⟨.bin .add .q (.reg .r9) (.imm 88), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site188 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[188]! s = effect 188 s := by
    have op : instructions[188]! = ⟨.lea .q .r8 {base := some .rsp, disp := 208}, 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site189 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[189]! s = effect 189 s := by
    have op : instructions[189]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 128}), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site190 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[190]! s = effect 190 s := by
    have op : instructions[190]! = ⟨.movx .zero .q .b .r11 (.mem {base := some .r8}), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site191 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[191]! s = effect 191 s := by
    have op : instructions[191]! = ⟨.mov .b (.mem {base := some .r9}) (.reg .r11), 3⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site192 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[192]! s = effect 192 s := by
    have op : instructions[192]! = ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site193 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[193]! s = effect 193 s := by
    have op : instructions[193]! = ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site194 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[194]! s = effect 194 s := by
    have op : instructions[194]! = ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site195 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[195]! s = effect 195 s := by
    have op : instructions[195]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site196 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-25)) = true)
    : X86.step instructions[196]! s = effect 196 s := by
    have op : instructions[196]! = ⟨.jcc .ne (-25), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site197 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[197]! s = effect 197 s := by
    have op : instructions[197]! = ⟨.mov .q (.reg .r10) (.imm 1), 7⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site198 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 7) = true)
    : X86.step instructions[198]! s = effect 198 s := by
    have op : instructions[198]! = ⟨.jmp (.rel (7)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site199 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[199]! s = effect 199 s := by
    have op : instructions[199]! = ⟨.mov .q (.reg .r10) (.imm 0), 7⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site200 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[200]! s = effect 200 s := by
    have op : instructions[200]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site201 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[201]! s = effect 201 s := by
    have op : instructions[201]! = ⟨.mov .q (.mem {base := some .rcx}) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site202 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[202]! s = effect 202 s := by
    have op : instructions[202]! = ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site203 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[203]! s = effect 203 s := by
    have op : instructions[203]! = ⟨.bin .add .q (.reg .rsp) (.imm 504), 7⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site204 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[204]! s = effect 204 s := by
    have op : instructions[204]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect5 (i : Fin 205) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [7, 18, 46, 49, 51, 61, 67, 69, 71, 73, 76, 79, 82, 85, 88, 91, 93, 105, 109, 113, 116, 139, 146, 160, 162, 177, 183, 196, 198] → canonical (destination i.val s) = true)
    (returning : i.val = 204 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 180 ≤ i.val ∧ i.val < 205) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site180 s running
  · exact site181 s running
  · exact site182 s running
  · exact site183 s running (reserve (by decide))
  · exact site184 s running
  · exact site185 s running
  · exact site186 s running
  · exact site187 s running
  · exact site188 s running
  · exact site189 s running
  · exact site190 s running
  · exact site191 s running
  · exact site192 s running
  · exact site193 s running
  · exact site194 s running
  · exact site195 s running
  · exact site196 s running (reserve (by decide))
  · exact site197 s running
  · exact site198 s running (reserve (by decide))
  · exact site199 s running
  · exact site200 s running
  · exact site201 s running
  · exact site202 s running
  · exact site203 s running
  · exact site204 s running (returning rfl)

end Libp2p.RpcPartial.X86_64
