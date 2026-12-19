import Proofs.CheckEventX86_64Scalar
namespace Libp2p.CheckEvent.X86_64
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option linter.unusedSimpArgs false

theorem site180 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[180]! s = effect 180 s := by
    have op : instructions[180]! = ⟨.bin .cmp .q (.reg .r8) (.imm 17), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site181 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 39) = true)
    : X86.step instructions[181]! s = effect 181 s := by
    have op : instructions[181]! = ⟨.jcc .ne (39), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site182 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[182]! s = effect 182 s := by
    have op : instructions[182]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site183 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 542) = true)
    : X86.step instructions[183]! s = effect 183 s := by
    have op : instructions[183]! = ⟨.jcc .b (542), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site184 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[184]! s = effect 184 s := by
    have op : instructions[184]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site185 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[185]! s = effect 185 s := by
    have op : instructions[185]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site186 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 528) = true)
    : X86.step instructions[186]! s = effect 186 s := by
    have op : instructions[186]! = ⟨.jcc .b (528), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site187 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[187]! s = effect 187 s := by
    have op : instructions[187]! = ⟨.bin .cmp .q (.reg .rax) (.imm 4), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site188 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 518) = true)
    : X86.step instructions[188]! s = effect 188 s := by
    have op : instructions[188]! = ⟨.jcc .ae (518), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site189 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 520) = true)
    : X86.step instructions[189]! s = effect 189 s := by
    have op : instructions[189]! = ⟨.jmp (.rel (520)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site190 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[190]! s = effect 190 s := by
    have op : instructions[190]! = ⟨.bin .cmp .q (.reg .r8) (.imm 18), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site191 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 15) = true)
    : X86.step instructions[191]! s = effect 191 s := by
    have op : instructions[191]! = ⟨.jcc .ne (15), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site192 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[192]! s = effect 192 s := by
    have op : instructions[192]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site193 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 497) = true)
    : X86.step instructions[193]! s = effect 193 s := by
    have op : instructions[193]! = ⟨.jcc .b (497), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site194 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 499) = true)
    : X86.step instructions[194]! s = effect 194 s := by
    have op : instructions[194]! = ⟨.jmp (.rel (499)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site195 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[195]! s = effect 195 s := by
    have op : instructions[195]! = ⟨.bin .cmp .q (.reg .r8) (.imm 19), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site196 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 63) = true)
    : X86.step instructions[196]! s = effect 196 s := by
    have op : instructions[196]! = ⟨.jcc .ne (63), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site197 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[197]! s = effect 197 s := by
    have op : instructions[197]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 160), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site198 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 473) = true)
    : X86.step instructions[198]! s = effect 198 s := by
    have op : instructions[198]! = ⟨.jcc .b (473), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site199 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[199]! s = effect 199 s := by
    have op : instructions[199]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site200 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[200]! s = effect 200 s := by
    have op : instructions[200]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site201 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 459) = true)
    : X86.step instructions[201]! s = effect 201 s := by
    have op : instructions[201]! = ⟨.jcc .b (459), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site202 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[202]! s = effect 202 s := by
    have op : instructions[202]! = ⟨.bin .cmp .q (.reg .rax) (.imm 257), 6⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site203 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 447) = true)
    : X86.step instructions[203]! s = effect 203 s := by
    have op : instructions[203]! = ⟨.jcc .ae (447), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site204 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[204]! s = effect 204 s := by
    have op : instructions[204]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site205 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[205]! s = effect 205 s := by
    have op : instructions[205]! = ⟨.bin .sub .q (.reg .r9) (.imm 160), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site206 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[206]! s = effect 206 s := by
    have op : instructions[206]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site207 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 428) = true)
    : X86.step instructions[207]! s = effect 207 s := by
    have op : instructions[207]! = ⟨.jcc .b (428), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site208 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 430) = true)
    : X86.step instructions[208]! s = effect 208 s := by
    have op : instructions[208]! = ⟨.jmp (.rel (430)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site209 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[209]! s = effect 209 s := by
    have op : instructions[209]! = ⟨.bin .cmp .q (.reg .r8) (.imm 20), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site210 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 94) = true)
    : X86.step instructions[210]! s = effect 210 s := by
    have op : instructions[210]! = ⟨.jcc .ne (94), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site211 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[211]! s = effect 211 s := by
    have op : instructions[211]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site212 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 407) = true)
    : X86.step instructions[212]! s = effect 212 s := by
    have op : instructions[212]! = ⟨.jcc .b (407), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site213 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[213]! s = effect 213 s := by
    have op : instructions[213]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site214 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[214]! s = effect 214 s := by
    have op : instructions[214]! = ⟨.bin .cmp .q (.reg .rax) (.imm 4), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site215 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 393) = true)
    : X86.step instructions[215]! s = effect 215 s := by
    have op : instructions[215]! = ⟨.jcc .ae (393), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect5 (i : Fin 323) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [3, 6, 8, 12, 15, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 37, 38, 40, 42, 43, 45, 47, 48, 50, 52, 55, 58, 60, 63, 64, 66, 67, 69, 71, 74, 76, 82, 85, 87, 92, 96, 101, 102, 104, 106, 111, 112, 114, 115, 117, 118, 120, 123, 125, 129, 130, 132, 135, 137, 141, 142, 144, 146, 149, 151, 154, 156, 160, 166, 168, 169, 171, 173, 176, 178, 179, 181, 183, 186, 188, 189, 191, 193, 194, 196, 198, 201, 203, 207, 208, 210, 212, 215, 217, 220, 223, 225, 229, 230, 232, 235, 237, 241, 242, 244, 246, 249, 251, 255, 261, 263, 268, 270, 275, 277, 278, 280, 282, 285, 287, 290, 292, 296, 297, 299, 301, 304, 306, 309, 313, 314, 316, 318, 320] → canonical (destination i.val s) = true)
    (returning : i.val = 322 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 180 ≤ i.val ∧ i.val < 216) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 ∨ i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site180 s running
  · exact site181 s running (reserve (by decide))
  · exact site182 s running
  · exact site183 s running (reserve (by decide))
  · exact site184 s running
  · exact site185 s running
  · exact site186 s running (reserve (by decide))
  · exact site187 s running
  · exact site188 s running (reserve (by decide))
  · exact site189 s running (reserve (by decide))
  · exact site190 s running
  · exact site191 s running (reserve (by decide))
  · exact site192 s running
  · exact site193 s running (reserve (by decide))
  · exact site194 s running (reserve (by decide))
  · exact site195 s running
  · exact site196 s running (reserve (by decide))
  · exact site197 s running
  · exact site198 s running (reserve (by decide))
  · exact site199 s running
  · exact site200 s running
  · exact site201 s running (reserve (by decide))
  · exact site202 s running
  · exact site203 s running (reserve (by decide))
  · exact site204 s running
  · exact site205 s running
  · exact site206 s running
  · exact site207 s running (reserve (by decide))
  · exact site208 s running (reserve (by decide))
  · exact site209 s running
  · exact site210 s running (reserve (by decide))
  · exact site211 s running
  · exact site212 s running (reserve (by decide))
  · exact site213 s running
  · exact site214 s running
  · exact site215 s running (reserve (by decide))

end Libp2p.CheckEvent.X86_64
