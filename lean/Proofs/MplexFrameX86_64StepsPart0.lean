import Proofs.MplexFrameX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site0 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[0]! s = effect 0 s := by
    have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 264), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site1 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[1]! s = effect 1 s := by
    have op : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdi), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site2 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[2]! s = effect 2 s := by
    have op : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site3 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[3]! s = effect 3 s := by
    have op : instructions[3]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site4 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[4]! s = effect 4 s := by
    have op : instructions[4]! = ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site5 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[5]! s = effect 5 s := by
    have op : instructions[5]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site6 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[6]! s = effect 6 s := by
    have op : instructions[6]! = ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site7 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[7]! s = effect 7 s := by
    have op : instructions[7]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.mov .q (.reg .r10) (.imm 1), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.shift .shl .q (.reg .r10) (.imm8 20), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.bin .add .q (.reg .r10) (.imm 1), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 879) = true)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.jcc .ae (879), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.shift .shr .q (.reg .r10) (.imm8 31), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 861) = true)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.jcc .ne (861), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.bin .and .q (.reg .r10) (.imm 7), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.bin .cmp .q (.reg .r10) (.imm 7), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 843) = true)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.jcc .e (843), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.mov .q (.mem {base := some .r8, disp := 1472}) (.reg .r9), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.mov .q (.reg .r11) (.imm 18446744073709551615), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.mem {base := some .r8, disp := 1464}) (.reg .r11), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.mov .q (.reg .r11) (.imm 0), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.mov .q (.mem {base := some .r8, disp := 1480}) (.reg .r11), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 1520}), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.shift .shr .q (.reg .r9) (.imm8 3), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site31 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r9), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site32 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.bin .and .q (.reg .r10) (.imm 1), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site33 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[33]! s = effect 33 s := by
    have op : instructions[33]! = ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r10), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site34 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[34]! s = effect 34 s := by
    have op : instructions[34]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site35 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[35]! s = effect 35 s := by
    have op : instructions[35]! = ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect0 (i : Fin 194) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [12, 16, 20, 36, 42, 44, 50, 53, 65, 66, 68, 72, 82, 85, 88, 90, 92, 97, 113, 144, 155, 166, 169, 184, 185, 190] → canonical (destination i.val s) = true)
    (returning : i.val = 193 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 0 ≤ i.val ∧ i.val < 36) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site12 s running (reserve (by decide))
  · exact site13 s running
  · exact site14 s running
  · exact site15 s running
  · exact site16 s running (reserve (by decide))
  · exact site17 s running
  · exact site18 s running
  · exact site19 s running
  · exact site20 s running (reserve (by decide))
  · exact site21 s running
  · exact site22 s running
  · exact site23 s running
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
  · exact site35 s running

end Libp2p.MplexFrame.X86_64
