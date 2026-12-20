import Proofs.MplexFrameX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site180 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[180]! s = effect 180 s := by
    have op : instructions[180]! = ⟨.mov .q (.reg .r11) (.mem {base := some .r10, disp := 72}), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site181 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[181]! s = effect 181 s := by
    have op : instructions[181]! = ⟨.mov .q (.mem {base := some .rsp, disp := 216}) (.reg .r11), 8⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site182 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[182]! s = effect 182 s := by
    have op : instructions[182]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site183 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[183]! s = effect 183 s := by
    have op : instructions[183]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site184 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-13772)) = true)
    : X86.step instructions[184]! s = effect 184 s := by
    have op : instructions[184]! = ⟨.call (.rel (-13772)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site185 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 25) = true)
    : X86.step instructions[185]! s = effect 185 s := by
    have op : instructions[185]! = ⟨.jmp (.rel (25)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site186 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[186]! s = effect 186 s := by
    have op : instructions[186]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site187 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[187]! s = effect 187 s := by
    have op : instructions[187]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site188 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[188]! s = effect 188 s := by
    have op : instructions[188]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site189 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[189]! s = effect 189 s := by
    have op : instructions[189]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site190 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-88343)) = true)
    : X86.step instructions[190]! s = effect 190 s := by
    have op : instructions[190]! = ⟨.call (.rel (-88343)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site191 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[191]! s = effect 191 s := by
    have op : instructions[191]! = ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site192 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[192]! s = effect 192 s := by
    have op : instructions[192]! = ⟨.bin .add .q (.reg .rsp) (.imm 264), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site193 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[193]! s = effect 193 s := by
    have op : instructions[193]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect5 (i : Fin 194) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [12, 16, 20, 36, 42, 44, 50, 53, 65, 66, 68, 72, 82, 85, 88, 90, 92, 97, 113, 144, 155, 166, 169, 184, 185, 190] → canonical (destination i.val s) = true)
    (returning : i.val = 193 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 180 ≤ i.val ∧ i.val < 194) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site180 s running
  · exact site181 s running
  · exact site182 s running
  · exact site183 s running
  · exact site184 s running (reserve (by decide))
  · exact site185 s running (reserve (by decide))
  · exact site186 s running
  · exact site187 s running
  · exact site188 s running
  · exact site189 s running
  · exact site190 s running (reserve (by decide))
  · exact site191 s running
  · exact site192 s running
  · exact site193 s running (returning rfl)

end Libp2p.MplexFrame.X86_64
