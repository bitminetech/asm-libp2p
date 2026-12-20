import Proofs.YamuxFrameX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site252 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[252]! s = effect 252 s := by
    have op : instructions[252]! = ⟨.mov .q (.mem {base := some .r8, disp := 1496}) (.reg .r10), 7⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site253 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 25) = true)
    : X86.step instructions[253]! s = effect 253 s := by
    have op : instructions[253]! = ⟨.jmp (.rel (25)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site254 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[254]! s = effect 254 s := by
    have op : instructions[254]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site255 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[255]! s = effect 255 s := by
    have op : instructions[255]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site256 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[256]! s = effect 256 s := by
    have op : instructions[256]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site257 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[257]! s = effect 257 s := by
    have op : instructions[257]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site258 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-87158)) = true)
    : X86.step instructions[258]! s = effect 258 s := by
    have op : instructions[258]! = ⟨.call (.rel (-87158)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site259 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[259]! s = effect 259 s := by
    have op : instructions[259]! = ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site260 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[260]! s = effect 260 s := by
    have op : instructions[260]! = ⟨.bin .add .q (.reg .rsp) (.imm 264), 7⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site261 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[261]! s = effect 261 s := by
    have op : instructions[261]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_yamux_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect7 (i : Fin 262) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [12, 65, 67, 70, 80, 83, 90, 93, 104, 107, 108, 111, 112, 132, 163, 174, 185, 188, 203, 204, 209, 212, 216, 219, 221, 223, 229, 236, 238, 244, 253, 258] → canonical (destination i.val s) = true)
    (returning : i.val = 261 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 252 ≤ i.val ∧ i.val < 262) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site252 s running
  · exact site253 s running (reserve (by decide))
  · exact site254 s running
  · exact site255 s running
  · exact site256 s running
  · exact site257 s running
  · exact site258 s running (reserve (by decide))
  · exact site259 s running
  · exact site260 s running
  · exact site261 s running (returning rfl)

end Libp2p.YamuxFrame.X86_64
