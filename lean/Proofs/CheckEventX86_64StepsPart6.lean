import Proofs.CheckEventX86_64Scalar
namespace Libp2p.CheckEvent.X86_64
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option linter.unusedSimpArgs false

theorem site216 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[216]! s = effect 216 s := by
    have op : instructions[216]! = ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site217 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 17) = true)
    : X86.step instructions[217]! s = effect 217 s := by
    have op : instructions[217]! = ⟨.jcc .e (17), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site218 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[218]! s = effect 218 s := by
    have op : instructions[218]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 1216}), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site219 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[219]! s = effect 219 s := by
    have op : instructions[219]! = ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site220 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 370) = true)
    : X86.step instructions[220]! s = effect 220 s := by
    have op : instructions[220]! = ⟨.jcc .e (370), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site221 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[221]! s = effect 221 s := by
    have op : instructions[221]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site222 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[222]! s = effect 222 s := by
    have op : instructions[222]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site223 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 356) = true)
    : X86.step instructions[223]! s = effect 223 s := by
    have op : instructions[223]! = ⟨.jcc .b (356), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site224 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[224]! s = effect 224 s := by
    have op : instructions[224]! = ⟨.bin .cmp .q (.reg .rax) (.imm 257), 6⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site225 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 344) = true)
    : X86.step instructions[225]! s = effect 225 s := by
    have op : instructions[225]! = ⟨.jcc .ae (344), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site226 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[226]! s = effect 226 s := by
    have op : instructions[226]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site227 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[227]! s = effect 227 s := by
    have op : instructions[227]! = ⟨.bin .sub .q (.reg .r9) (.imm 32), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site228 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[228]! s = effect 228 s := by
    have op : instructions[228]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site229 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 328) = true)
    : X86.step instructions[229]! s = effect 229 s := by
    have op : instructions[229]! = ⟨.jcc .b (328), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site230 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 330) = true)
    : X86.step instructions[230]! s = effect 230 s := by
    have op : instructions[230]! = ⟨.jmp (.rel (330)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site231 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[231]! s = effect 231 s := by
    have op : instructions[231]! = ⟨.bin .cmp .q (.reg .r8) (.imm 21), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site232 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 47) = true)
    : X86.step instructions[232]! s = effect 232 s := by
    have op : instructions[232]! = ⟨.jcc .ne (47), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site233 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[233]! s = effect 233 s := by
    have op : instructions[233]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site234 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[234]! s = effect 234 s := by
    have op : instructions[234]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site235 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 303) = true)
    : X86.step instructions[235]! s = effect 235 s := by
    have op : instructions[235]! = ⟨.jcc .b (303), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site236 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[236]! s = effect 236 s := by
    have op : instructions[236]! = ⟨.bin .cmp .q (.reg .rax) (.imm 257), 6⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site237 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 291) = true)
    : X86.step instructions[237]! s = effect 237 s := by
    have op : instructions[237]! = ⟨.jcc .ae (291), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site238 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[238]! s = effect 238 s := by
    have op : instructions[238]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site239 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[239]! s = effect 239 s := by
    have op : instructions[239]! = ⟨.bin .sub .q (.reg .r9) (.imm 24), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site240 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[240]! s = effect 240 s := by
    have op : instructions[240]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site241 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 275) = true)
    : X86.step instructions[241]! s = effect 241 s := by
    have op : instructions[241]! = ⟨.jcc .b (275), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site242 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 277) = true)
    : X86.step instructions[242]! s = effect 242 s := by
    have op : instructions[242]! = ⟨.jmp (.rel (277)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site243 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[243]! s = effect 243 s := by
    have op : instructions[243]! = ⟨.bin .cmp .q (.reg .r8) (.imm 22), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site244 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 140) = true)
    : X86.step instructions[244]! s = effect 244 s := by
    have op : instructions[244]! = ⟨.jcc .ne (140), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site245 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[245]! s = effect 245 s := by
    have op : instructions[245]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 56), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site246 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 250) = true)
    : X86.step instructions[246]! s = effect 246 s := by
    have op : instructions[246]! = ⟨.jcc .b (250), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site247 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[247]! s = effect 247 s := by
    have op : instructions[247]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site248 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[248]! s = effect 248 s := by
    have op : instructions[248]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site249 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 236) = true)
    : X86.step instructions[249]! s = effect 249 s := by
    have op : instructions[249]! = ⟨.jcc .b (236), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site250 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[250]! s = effect 250 s := by
    have op : instructions[250]! = ⟨.bin .cmp .q (.reg .rax) (.imm 257), 6⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site251 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 224) = true)
    : X86.step instructions[251]! s = effect 251 s := by
    have op : instructions[251]! = ⟨.jcc .ae (224), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect6 (i : Fin 323) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [3, 6, 8, 12, 15, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 37, 38, 40, 42, 43, 45, 47, 48, 50, 52, 55, 58, 60, 63, 64, 66, 67, 69, 71, 74, 76, 82, 85, 87, 92, 96, 101, 102, 104, 106, 111, 112, 114, 115, 117, 118, 120, 123, 125, 129, 130, 132, 135, 137, 141, 142, 144, 146, 149, 151, 154, 156, 160, 166, 168, 169, 171, 173, 176, 178, 179, 181, 183, 186, 188, 189, 191, 193, 194, 196, 198, 201, 203, 207, 208, 210, 212, 215, 217, 220, 223, 225, 229, 230, 232, 235, 237, 241, 242, 244, 246, 249, 251, 255, 261, 263, 268, 270, 275, 277, 278, 280, 282, 285, 287, 290, 292, 296, 297, 299, 301, 304, 306, 309, 313, 314, 316, 318, 320] → canonical (destination i.val s) = true)
    (returning : i.val = 322 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 216 ≤ i.val ∧ i.val < 252) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 ∨ i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 ∨ i = 246 ∨ i = 247 ∨ i = 248 ∨ i = 249 ∨ i = 250 ∨ i = 251 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site216 s running
  · exact site217 s running (reserve (by decide))
  · exact site218 s running
  · exact site219 s running
  · exact site220 s running (reserve (by decide))
  · exact site221 s running
  · exact site222 s running
  · exact site223 s running (reserve (by decide))
  · exact site224 s running
  · exact site225 s running (reserve (by decide))
  · exact site226 s running
  · exact site227 s running
  · exact site228 s running
  · exact site229 s running (reserve (by decide))
  · exact site230 s running (reserve (by decide))
  · exact site231 s running
  · exact site232 s running (reserve (by decide))
  · exact site233 s running
  · exact site234 s running
  · exact site235 s running (reserve (by decide))
  · exact site236 s running
  · exact site237 s running (reserve (by decide))
  · exact site238 s running
  · exact site239 s running
  · exact site240 s running
  · exact site241 s running (reserve (by decide))
  · exact site242 s running (reserve (by decide))
  · exact site243 s running
  · exact site244 s running (reserve (by decide))
  · exact site245 s running
  · exact site246 s running (reserve (by decide))
  · exact site247 s running
  · exact site248 s running
  · exact site249 s running (reserve (by decide))
  · exact site250 s running
  · exact site251 s running (reserve (by decide))

end Libp2p.CheckEvent.X86_64
