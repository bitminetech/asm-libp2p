import Proofs.CheckEventX86_64Scalar
namespace Libp2p.CheckEvent.X86_64
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option linter.unusedSimpArgs false

theorem site252 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[252]! s = effect 252 s := by
    have op : instructions[252]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site253 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[253]! s = effect 253 s := by
    have op : instructions[253]! = ⟨.bin .sub .q (.reg .r9) (.imm 56), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site254 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[254]! s = effect 254 s := by
    have op : instructions[254]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site255 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 208) = true)
    : X86.step instructions[255]! s = effect 255 s := by
    have op : instructions[255]! = ⟨.jcc .b (208), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site256 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[256]! s = effect 256 s := by
    have op : instructions[256]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rdx, disp := 688}), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site257 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[257]! s = effect 257 s := by
    have op : instructions[257]! = ⟨.bin .sub .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site258 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[258]! s = effect 258 s := by
    have op : instructions[258]! = ⟨.bin .and .q (.reg .r9) (.imm 18446744073709551608), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site259 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[259]! s = effect 259 s := by
    have op : instructions[259]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 32}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site260 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[260]! s = effect 260 s := by
    have op : instructions[260]! = ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site261 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 181) = true)
    : X86.step instructions[261]! s = effect 261 s := by
    have op : instructions[261]! = ⟨.jcc .b (181), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site262 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[262]! s = effect 262 s := by
    have op : instructions[262]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site263 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 172) = true)
    : X86.step instructions[263]! s = effect 263 s := by
    have op : instructions[263]! = ⟨.jcc .b (172), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site264 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[264]! s = effect 264 s := by
    have op : instructions[264]! = ⟨.bin .sub .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site265 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[265]! s = effect 265 s := by
    have op : instructions[265]! = ⟨.bin .and .q (.reg .r9) (.imm 18446744073709551608), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site266 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[266]! s = effect 266 s := by
    have op : instructions[266]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 40}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site267 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[267]! s = effect 267 s := by
    have op : instructions[267]! = ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site268 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 152) = true)
    : X86.step instructions[268]! s = effect 268 s := by
    have op : instructions[268]! = ⟨.jcc .b (152), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site269 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[269]! s = effect 269 s := by
    have op : instructions[269]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site270 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 143) = true)
    : X86.step instructions[270]! s = effect 270 s := by
    have op : instructions[270]! = ⟨.jcc .b (143), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site271 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[271]! s = effect 271 s := by
    have op : instructions[271]! = ⟨.bin .sub .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site272 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[272]! s = effect 272 s := by
    have op : instructions[272]! = ⟨.bin .and .q (.reg .r9) (.imm 18446744073709551608), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site273 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[273]! s = effect 273 s := by
    have op : instructions[273]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site274 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[274]! s = effect 274 s := by
    have op : instructions[274]! = ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site275 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 127) = true)
    : X86.step instructions[275]! s = effect 275 s := by
    have op : instructions[275]! = ⟨.jcc .b (127), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site276 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[276]! s = effect 276 s := by
    have op : instructions[276]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site277 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 122) = true)
    : X86.step instructions[277]! s = effect 277 s := by
    have op : instructions[277]! = ⟨.jcc .b (122), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site278 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 127) = true)
    : X86.step instructions[278]! s = effect 278 s := by
    have op : instructions[278]! = ⟨.jmp (.rel (127)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site279 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[279]! s = effect 279 s := by
    have op : instructions[279]! = ⟨.bin .cmp .q (.reg .r8) (.imm 23), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site280 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 54) = true)
    : X86.step instructions[280]! s = effect 280 s := by
    have op : instructions[280]! = ⟨.jcc .ne (54), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site281 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[281]! s = effect 281 s := by
    have op : instructions[281]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 40), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site282 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 108) = true)
    : X86.step instructions[282]! s = effect 282 s := by
    have op : instructions[282]! = ⟨.jcc .b (108), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site283 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[283]! s = effect 283 s := by
    have op : instructions[283]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site284 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[284]! s = effect 284 s := by
    have op : instructions[284]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site285 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 98) = true)
    : X86.step instructions[285]! s = effect 285 s := by
    have op : instructions[285]! = ⟨.jcc .b (98), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site286 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[286]! s = effect 286 s := by
    have op : instructions[286]! = ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site287 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 92) = true)
    : X86.step instructions[287]! s = effect 287 s := by
    have op : instructions[287]! = ⟨.jcc .ae (92), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect7 (i : Fin 323) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [3, 6, 8, 12, 15, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 37, 38, 40, 42, 43, 45, 47, 48, 50, 52, 55, 58, 60, 63, 64, 66, 67, 69, 71, 74, 76, 82, 85, 87, 92, 96, 101, 102, 104, 106, 111, 112, 114, 115, 117, 118, 120, 123, 125, 129, 130, 132, 135, 137, 141, 142, 144, 146, 149, 151, 154, 156, 160, 166, 168, 169, 171, 173, 176, 178, 179, 181, 183, 186, 188, 189, 191, 193, 194, 196, 198, 201, 203, 207, 208, 210, 212, 215, 217, 220, 223, 225, 229, 230, 232, 235, 237, 241, 242, 244, 246, 249, 251, 255, 261, 263, 268, 270, 275, 277, 278, 280, 282, 285, 287, 290, 292, 296, 297, 299, 301, 304, 306, 309, 313, 314, 316, 318, 320] → canonical (destination i.val s) = true)
    (returning : i.val = 322 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 252 ≤ i.val ∧ i.val < 288) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 ∨ i = 264 ∨ i = 265 ∨ i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 ∨ i = 270 ∨ i = 271 ∨ i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 ∨ i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 ∨ i = 285 ∨ i = 286 ∨ i = 287 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site252 s running
  · exact site253 s running
  · exact site254 s running
  · exact site255 s running (reserve (by decide))
  · exact site256 s running
  · exact site257 s running
  · exact site258 s running
  · exact site259 s running
  · exact site260 s running
  · exact site261 s running (reserve (by decide))
  · exact site262 s running
  · exact site263 s running (reserve (by decide))
  · exact site264 s running
  · exact site265 s running
  · exact site266 s running
  · exact site267 s running
  · exact site268 s running (reserve (by decide))
  · exact site269 s running
  · exact site270 s running (reserve (by decide))
  · exact site271 s running
  · exact site272 s running
  · exact site273 s running
  · exact site274 s running
  · exact site275 s running (reserve (by decide))
  · exact site276 s running
  · exact site277 s running (reserve (by decide))
  · exact site278 s running (reserve (by decide))
  · exact site279 s running
  · exact site280 s running (reserve (by decide))
  · exact site281 s running
  · exact site282 s running (reserve (by decide))
  · exact site283 s running
  · exact site284 s running
  · exact site285 s running (reserve (by decide))
  · exact site286 s running
  · exact site287 s running (reserve (by decide))

end Libp2p.CheckEvent.X86_64
