import Proofs.CheckEventX86_64Scalar
namespace Libp2p.CheckEvent.X86_64
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option linter.unusedSimpArgs false

theorem site72 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[72]! s = effect 72 s := by
    have op : instructions[72]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 32}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site73 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[73]! s = effect 73 s := by
    have op : instructions[73]! = ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site74 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1021) = true)
    : X86.step instructions[74]! s = effect 74 s := by
    have op : instructions[74]! = ⟨.jcc .b (1021), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site75 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[75]! s = effect 75 s := by
    have op : instructions[75]! = ⟨.bin .cmp .q (.reg .rax) (.imm 5), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site76 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1011) = true)
    : X86.step instructions[76]! s = effect 76 s := by
    have op : instructions[76]! = ⟨.jcc .ae (1011), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site77 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[77]! s = effect 77 s := by
    have op : instructions[77]! = ⟨.mov .q (.reg .r10) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site78 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[78]! s = effect 78 s := by
    have op : instructions[78]! = ⟨.bin .add .q (.reg .r10) (.imm 40), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site79 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[79]! s = effect 79 s := by
    have op : instructions[79]! = ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site80 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[80]! s = effect 80 s := by
    have op : instructions[80]! = ⟨.bin .sub .q (.reg .r9) (.imm 40), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site81 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[81]! s = effect 81 s := by
    have op : instructions[81]! = ⟨.bin .cmp .q (.reg .r9) (.imm 136), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site82 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 984) = true)
    : X86.step instructions[82]! s = effect 82 s := by
    have op : instructions[82]! = ⟨.jcc .b (984), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site83 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[83]! s = effect 83 s := by
    have op : instructions[83]! = ⟨.mov .q (.reg .r8) (.mem {base := some .r10}), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site84 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[84]! s = effect 84 s := by
    have op : instructions[84]! = ⟨.bin .cmp .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site85 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 971) = true)
    : X86.step instructions[85]! s = effect 85 s := by
    have op : instructions[85]! = ⟨.jcc .b (971), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site86 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[86]! s = effect 86 s := by
    have op : instructions[86]! = ⟨.bin .cmp .q (.reg .r8) (.imm 129), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site87 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 958) = true)
    : X86.step instructions[87]! s = effect 87 s := by
    have op : instructions[87]! = ⟨.jcc .ae (958), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site88 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[88]! s = effect 88 s := by
    have op : instructions[88]! = ⟨.mov .q (.reg .rsi) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site89 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[89]! s = effect 89 s := by
    have op : instructions[89]! = ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site90 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[90]! s = effect 90 s := by
    have op : instructions[90]! = ⟨.movx .zero .d .b .rdx (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site91 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[91]! s = effect 91 s := by
    have op : instructions[91]! = ⟨.bin .cmp .q (.reg .rdx) (.imm 10), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site92 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 938) = true)
    : X86.step instructions[92]! s = effect 92 s := by
    have op : instructions[92]! = ⟨.jcc .e (938), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site93 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[93]! s = effect 93 s := by
    have op : instructions[93]! = ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site94 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[94]! s = effect 94 s := by
    have op : instructions[94]! = ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site95 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[95]! s = effect 95 s := by
    have op : instructions[95]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site96 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-27)) = true)
    : X86.step instructions[96]! s = effect 96 s := by
    have op : instructions[96]! = ⟨.jcc .ne (-27), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site97 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[97]! s = effect 97 s := by
    have op : instructions[97]! = ⟨.bin .add .q (.reg .r10) (.imm 136), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site98 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[98]! s = effect 98 s := by
    have op : instructions[98]! = ⟨.bin .sub .q (.reg .r9) (.imm 136), 7⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site99 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[99]! s = effect 99 s := by
    have op : instructions[99]! = ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site100 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[100]! s = effect 100 s := by
    have op : instructions[100]! = ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site101 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-97)) = true)
    : X86.step instructions[101]! s = effect 101 s := by
    have op : instructions[101]! = ⟨.jcc .ne (-97), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site102 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 902) = true)
    : X86.step instructions[102]! s = effect 102 s := by
    have op : instructions[102]! = ⟨.jmp (.rel (902)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site103 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[103]! s = effect 103 s := by
    have op : instructions[103]! = ⟨.bin .cmp .q (.reg .r8) (.imm 10), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site104 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 35) = true)
    : X86.step instructions[104]! s = effect 104 s := by
    have op : instructions[104]! = ⟨.jcc .ne (35), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site105 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[105]! s = effect 105 s := by
    have op : instructions[105]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site106 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 879) = true)
    : X86.step instructions[106]! s = effect 106 s := by
    have op : instructions[106]! = ⟨.jcc .b (879), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site107 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[107]! s = effect 107 s := by
    have op : instructions[107]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ := rfl
    rw [op]
    check_check_event_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect2 (i : Fin 323) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [3, 6, 8, 12, 15, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 37, 38, 40, 42, 43, 45, 47, 48, 50, 52, 55, 58, 60, 63, 64, 66, 67, 69, 71, 74, 76, 82, 85, 87, 92, 96, 101, 102, 104, 106, 111, 112, 114, 115, 117, 118, 120, 123, 125, 129, 130, 132, 135, 137, 141, 142, 144, 146, 149, 151, 154, 156, 160, 166, 168, 169, 171, 173, 176, 178, 179, 181, 183, 186, 188, 189, 191, 193, 194, 196, 198, 201, 203, 207, 208, 210, 212, 215, 217, 220, 223, 225, 229, 230, 232, 235, 237, 241, 242, 244, 246, 249, 251, 255, 261, 263, 268, 270, 275, 277, 278, 280, 282, 285, 287, 290, 292, 296, 297, 299, 301, 304, 306, 309, 313, 314, 316, 318, 320] → canonical (destination i.val s) = true)
    (returning : i.val = 322 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 72 ≤ i.val ∧ i.val < 108) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site72 s running
  · exact site73 s running
  · exact site74 s running (reserve (by decide))
  · exact site75 s running
  · exact site76 s running (reserve (by decide))
  · exact site77 s running
  · exact site78 s running
  · exact site79 s running
  · exact site80 s running
  · exact site81 s running
  · exact site82 s running (reserve (by decide))
  · exact site83 s running
  · exact site84 s running
  · exact site85 s running (reserve (by decide))
  · exact site86 s running
  · exact site87 s running (reserve (by decide))
  · exact site88 s running
  · exact site89 s running
  · exact site90 s running
  · exact site91 s running
  · exact site92 s running (reserve (by decide))
  · exact site93 s running
  · exact site94 s running
  · exact site95 s running
  · exact site96 s running (reserve (by decide))
  · exact site97 s running
  · exact site98 s running
  · exact site99 s running
  · exact site100 s running
  · exact site101 s running (reserve (by decide))
  · exact site102 s running (reserve (by decide))
  · exact site103 s running
  · exact site104 s running (reserve (by decide))
  · exact site105 s running
  · exact site106 s running (reserve (by decide))
  · exact site107 s running

end Libp2p.CheckEvent.X86_64
