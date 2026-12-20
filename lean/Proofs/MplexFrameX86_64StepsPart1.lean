import Proofs.MplexFrameX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site36 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-87674)) = true)
    : X86.step instructions[36]! s = effect 36 s := by
    have op : instructions[36]! = ⟨.call (.rel (-87674)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site37 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site38 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.bin .and .q (.reg .r9) (.imm 7), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 88}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 118) = true)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.jcc .ne (118), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site43 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 722) = true)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.jcc .ne (722), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site45 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[45]! s = effect 45 s := by
    have op : instructions[45]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site46 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[46]! s = effect 46 s := by
    have op : instructions[46]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site47 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[47]! s = effect 47 s := by
    have op : instructions[47]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site48 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[48]! s = effect 48 s := by
    have op : instructions[48]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site49 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[49]! s = effect 49 s := by
    have op : instructions[49]! = ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site50 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-94970)) = true)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.call (.rel (-94970)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 88}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site52 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site53 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 702) = true)
    : X86.step instructions[53]! s = effect 53 s := by
    have op : instructions[53]! = ⟨.jcc .ne (702), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site54 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[54]! s = effect 54 s := by
    have op : instructions[54]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site55 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[55]! s = effect 55 s := by
    have op : instructions[55]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site56 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[56]! s = effect 56 s := by
    have op : instructions[56]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site57 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[57]! s = effect 57 s := by
    have op : instructions[57]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site58 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[58]! s = effect 58 s := by
    have op : instructions[58]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site59 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[59]! s = effect 59 s := by
    have op : instructions[59]! = ⟨.bin .add .q (.reg .r9) (.imm 5), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site60 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[60]! s = effect 60 s := by
    have op : instructions[60]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site61 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[61]! s = effect 61 s := by
    have op : instructions[61]! = ⟨.bin .add .q (.reg .r8) (.imm 1632), 7⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site62 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[62]! s = effect 62 s := by
    have op : instructions[62]! = ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site63 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[63]! s = effect 63 s := by
    have op : instructions[63]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site64 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[64]! s = effect 64 s := by
    have op : instructions[64]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site65 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-87731)) = true)
    : X86.step instructions[65]! s = effect 65 s := by
    have op : instructions[65]! = ⟨.call (.rel (-87731)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site66 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 639) = true)
    : X86.step instructions[66]! s = effect 66 s := by
    have op : instructions[66]! = ⟨.jmp (.rel (639)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site67 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[67]! s = effect 67 s := by
    have op : instructions[67]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site68 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 629) = true)
    : X86.step instructions[68]! s = effect 68 s := by
    have op : instructions[68]! = ⟨.jcc .e (629), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site69 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[69]! s = effect 69 s := by
    have op : instructions[69]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site70 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[70]! s = effect 70 s := by
    have op : instructions[70]! = ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site71 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[71]! s = effect 71 s := by
    have op : instructions[71]! = ⟨.lea .q .rdx {base := some .rsp, disp := 96}, 5⟩ := rfl
    rw [op]
    check_mplex_frame_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect1 (i : Fin 194) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [12, 16, 20, 36, 42, 44, 50, 53, 65, 66, 68, 72, 82, 85, 88, 90, 92, 97, 113, 144, 155, 166, 169, 184, 185, 190] → canonical (destination i.val s) = true)
    (returning : i.val = 193 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 36 ≤ i.val ∧ i.val < 72) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site36 s running (reserve (by decide))
  · exact site37 s running
  · exact site38 s running
  · exact site39 s running
  · exact site40 s running
  · exact site41 s running
  · exact site42 s running (reserve (by decide))
  · exact site43 s running
  · exact site44 s running (reserve (by decide))
  · exact site45 s running
  · exact site46 s running
  · exact site47 s running
  · exact site48 s running
  · exact site49 s running
  · exact site50 s running (reserve (by decide))
  · exact site51 s running
  · exact site52 s running
  · exact site53 s running (reserve (by decide))
  · exact site54 s running
  · exact site55 s running
  · exact site56 s running
  · exact site57 s running
  · exact site58 s running
  · exact site59 s running
  · exact site60 s running
  · exact site61 s running
  · exact site62 s running
  · exact site63 s running
  · exact site64 s running
  · exact site65 s running (reserve (by decide))
  · exact site66 s running (reserve (by decide))
  · exact site67 s running
  · exact site68 s running (reserve (by decide))
  · exact site69 s running
  · exact site70 s running
  · exact site71 s running

end Libp2p.MplexFrame.X86_64
