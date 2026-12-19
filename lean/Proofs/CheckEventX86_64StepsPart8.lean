import Proofs.CheckEventX86_64Scalar
namespace Libp2p.CheckEvent.X86_64
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option linter.unusedSimpArgs false

theorem site288 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[288]! s = effect 288 s := by
    have op : instructions[288]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 32}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site289 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[289]! s = effect 289 s := by
    have op : instructions[289]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site290 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 82) = true)
    : X86.step instructions[290]! s = effect 290 s := by
    have op : instructions[290]! = ⟨.jcc .b (82), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site291 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[291]! s = effect 291 s := by
    have op : instructions[291]! = ⟨.bin .cmp .q (.reg .rax) (.imm 257), 6⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site292 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 74) = true)
    : X86.step instructions[292]! s = effect 292 s := by
    have op : instructions[292]! = ⟨.jcc .ae (74), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site293 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[293]! s = effect 293 s := by
    have op : instructions[293]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site294 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[294]! s = effect 294 s := by
    have op : instructions[294]! = ⟨.bin .sub .q (.reg .r9) (.imm 40), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site295 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[295]! s = effect 295 s := by
    have op : instructions[295]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site296 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 62) = true)
    : X86.step instructions[296]! s = effect 296 s := by
    have op : instructions[296]! = ⟨.jcc .b (62), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site297 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 67) = true)
    : X86.step instructions[297]! s = effect 297 s := by
    have op : instructions[297]! = ⟨.jmp (.rel (67)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site298 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[298]! s = effect 298 s := by
    have op : instructions[298]! = ⟨.bin .cmp .q (.reg .r8) (.imm 24), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site299 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 54) = true)
    : X86.step instructions[299]! s = effect 299 s := by
    have op : instructions[299]! = ⟨.jcc .ne (54), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site300 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[300]! s = effect 300 s := by
    have op : instructions[300]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 64), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site301 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 48) = true)
    : X86.step instructions[301]! s = effect 301 s := by
    have op : instructions[301]! = ⟨.jcc .b (48), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site302 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[302]! s = effect 302 s := by
    have op : instructions[302]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 1520}), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site303 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[303]! s = effect 303 s := by
    have op : instructions[303]! = ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site304 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 35) = true)
    : X86.step instructions[304]! s = effect 304 s := by
    have op : instructions[304]! = ⟨.jcc .e (35), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site305 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[305]! s = effect 305 s := by
    have op : instructions[305]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 65601), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site306 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 26) = true)
    : X86.step instructions[306]! s = effect 306 s := by
    have op : instructions[306]! = ⟨.jcc .ae (26), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site307 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[307]! s = effect 307 s := by
    have op : instructions[307]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 56}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site308 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[308]! s = effect 308 s := by
    have op : instructions[308]! = ⟨.bin .cmp .q (.reg .rax) (.imm 65536), 6⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site309 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 14) = true)
    : X86.step instructions[309]! s = effect 309 s := by
    have op : instructions[309]! = ⟨.jcc .ae (14), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site310 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[310]! s = effect 310 s := by
    have op : instructions[310]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site311 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[311]! s = effect 311 s := by
    have op : instructions[311]! = ⟨.bin .sub .q (.reg .r9) (.imm 64), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site312 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[312]! s = effect 312 s := by
    have op : instructions[312]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site313 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 2) = true)
    : X86.step instructions[313]! s = effect 313 s := by
    have op : instructions[313]! = ⟨.jcc .b (2), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site314 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 14) = true)
    : X86.step instructions[314]! s = effect 314 s := by
    have op : instructions[314]! = ⟨.jmp (.rel (14)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site315 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[315]! s = effect 315 s := by
    have op : instructions[315]! = ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site316 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 16) = true)
    : X86.step instructions[316]! s = effect 316 s := by
    have op : instructions[316]! = ⟨.jmp (.rel (16)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site317 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[317]! s = effect 317 s := by
    have op : instructions[317]! = ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site318 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 9) = true)
    : X86.step instructions[318]! s = effect 318 s := by
    have op : instructions[318]! = ⟨.jmp (.rel (9)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site319 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[319]! s = effect 319 s := by
    have op : instructions[319]! = ⟨.bin .add .q (.reg .rdi) (.imm 24), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site320 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 20) = true)
    : X86.step instructions[320]! s = effect 320 s := by
    have op : instructions[320]! = ⟨.call (.rel (20)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site321 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[321]! s = effect 321 s := by
    have op : instructions[321]! = ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site322 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[322]! s = effect 322 s := by
    have op : instructions[322]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect8 (i : Fin 323) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [3, 6, 8, 12, 15, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 37, 38, 40, 42, 43, 45, 47, 48, 50, 52, 55, 58, 60, 63, 64, 66, 67, 69, 71, 74, 76, 82, 85, 87, 92, 96, 101, 102, 104, 106, 111, 112, 114, 115, 117, 118, 120, 123, 125, 129, 130, 132, 135, 137, 141, 142, 144, 146, 149, 151, 154, 156, 160, 166, 168, 169, 171, 173, 176, 178, 179, 181, 183, 186, 188, 189, 191, 193, 194, 196, 198, 201, 203, 207, 208, 210, 212, 215, 217, 220, 223, 225, 229, 230, 232, 235, 237, 241, 242, 244, 246, 249, 251, 255, 261, 263, 268, 270, 275, 277, 278, 280, 282, 285, 287, 290, 292, 296, 297, 299, 301, 304, 306, 309, 313, 314, 316, 318, 320] → canonical (destination i.val s) = true)
    (returning : i.val = 322 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 288 ≤ i.val ∧ i.val < 323) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 ∨ i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 ∨ i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 ∨ i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 ∨ i = 314 ∨ i = 315 ∨ i = 316 ∨ i = 317 ∨ i = 318 ∨ i = 319 ∨ i = 320 ∨ i = 321 ∨ i = 322 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site288 s running
  · exact site289 s running
  · exact site290 s running (reserve (by decide))
  · exact site291 s running
  · exact site292 s running (reserve (by decide))
  · exact site293 s running
  · exact site294 s running
  · exact site295 s running
  · exact site296 s running (reserve (by decide))
  · exact site297 s running (reserve (by decide))
  · exact site298 s running
  · exact site299 s running (reserve (by decide))
  · exact site300 s running
  · exact site301 s running (reserve (by decide))
  · exact site302 s running
  · exact site303 s running
  · exact site304 s running (reserve (by decide))
  · exact site305 s running
  · exact site306 s running (reserve (by decide))
  · exact site307 s running
  · exact site308 s running
  · exact site309 s running (reserve (by decide))
  · exact site310 s running
  · exact site311 s running
  · exact site312 s running
  · exact site313 s running (reserve (by decide))
  · exact site314 s running (reserve (by decide))
  · exact site315 s running
  · exact site316 s running (reserve (by decide))
  · exact site317 s running
  · exact site318 s running (reserve (by decide))
  · exact site319 s running
  · exact site320 s running (reserve (by decide))
  · exact site321 s running
  · exact site322 s running (returning rfl)

end Libp2p.CheckEvent.X86_64
