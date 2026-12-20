import Proofs.RpcPartialX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcPartial.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site72 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[72]! s = effect 72 s := by
    have op : instructions[72]! = ⟨.bin .cmp .q (.reg .r9) (.imm 4), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site73 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + (-190)) = true)
    : X86.step instructions[73]! s = effect 73 s := by
    have op : instructions[73]! = ⟨.jcc .ne (-190), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site74 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[74]! s = effect 74 s := by
    have op : instructions[74]! = ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site75 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[75]! s = effect 75 s := by
    have op : instructions[75]! = ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .r11), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site76 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-205)) = true)
    : X86.step instructions[76]! s = effect 76 s := by
    have op : instructions[76]! = ⟨.jmp (.rel (-205)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site77 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[77]! s = effect 77 s := by
    have op : instructions[77]! = ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site78 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[78]! s = effect 78 s := by
    have op : instructions[78]! = ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .r11), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site79 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-223)) = true)
    : X86.step instructions[79]! s = effect 79 s := by
    have op : instructions[79]! = ⟨.jmp (.rel (-223)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site80 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[80]! s = effect 80 s := by
    have op : instructions[80]! = ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site81 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[81]! s = effect 81 s := by
    have op : instructions[81]! = ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r11), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site82 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-238)) = true)
    : X86.step instructions[82]! s = effect 82 s := by
    have op : instructions[82]! = ⟨.jmp (.rel (-238)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site83 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[83]! s = effect 83 s := by
    have op : instructions[83]! = ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site84 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[84]! s = effect 84 s := by
    have op : instructions[84]! = ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r11), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site85 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-253)) = true)
    : X86.step instructions[85]! s = effect 85 s := by
    have op : instructions[85]! = ⟨.jmp (.rel (-253)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site86 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[86]! s = effect 86 s := by
    have op : instructions[86]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site87 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[87]! s = effect 87 s := by
    have op : instructions[87]! = ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site88 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 543) = true)
    : X86.step instructions[88]! s = effect 88 s := by
    have op : instructions[88]! = ⟨.jcc .e (543), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site89 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[89]! s = effect 89 s := by
    have op : instructions[89]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 128}), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site90 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[90]! s = effect 90 s := by
    have op : instructions[90]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site91 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 525) = true)
    : X86.step instructions[91]! s = effect 91 s := by
    have op : instructions[91]! = ⟨.jcc .e (525), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site92 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[92]! s = effect 92 s := by
    have op : instructions[92]! = ⟨.bin .cmp .q (.reg .r10) (.imm 257), 7⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site93 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 512) = true)
    : X86.step instructions[93]! s = effect 93 s := by
    have op : instructions[93]! = ⟨.jcc .ae (512), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site94 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[94]! s = effect 94 s := by
    have op : instructions[94]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site95 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[95]! s = effect 95 s := by
    have op : instructions[95]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 120}), 5⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site96 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[96]! s = effect 96 s := by
    have op : instructions[96]! = ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site97 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[97]! s = effect 97 s := by
    have op : instructions[97]! = ⟨.lea .q .r9 {base := some .rsp, disp := 208}, 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site98 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[98]! s = effect 98 s := by
    have op : instructions[98]! = ⟨.mov .q (.mem {base := some .rsp, disp := 192}) (.reg .r10), 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site99 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[99]! s = effect 99 s := by
    have op : instructions[99]! = ⟨.movx .zero .q .b .r11 (.mem {base := some .r8}), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site100 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[100]! s = effect 100 s := by
    have op : instructions[100]! = ⟨.mov .b (.mem {base := some .r9}) (.reg .r11), 3⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site101 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[101]! s = effect 101 s := by
    have op : instructions[101]! = ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site102 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[102]! s = effect 102 s := by
    have op : instructions[102]! = ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site103 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[103]! s = effect 103 s := by
    have op : instructions[103]! = ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site104 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[104]! s = effect 104 s := by
    have op : instructions[104]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site105 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-25)) = true)
    : X86.step instructions[105]! s = effect 105 s := by
    have op : instructions[105]! = ⟨.jcc .ne (-25), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site106 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[106]! s = effect 106 s := by
    have op : instructions[106]! = ⟨.lea .q .rdi {base := some .rsp, disp := 208}, 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site107 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[107]! s = effect 107 s := by
    have op : instructions[107]! = ⟨.lea .q .rsi {base := some .rsp, disp := 192}, 8⟩ := rfl
    rw [op]
    check_rpc_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect2 (i : Fin 205) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [7, 18, 46, 49, 51, 61, 67, 69, 71, 73, 76, 79, 82, 85, 88, 91, 93, 105, 109, 113, 116, 139, 146, 160, 162, 177, 183, 196, 198] → canonical (destination i.val s) = true)
    (returning : i.val = 204 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 72 ≤ i.val ∧ i.val < 108) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site72 s running
  · exact site73 s running (reserve (by decide))
  · exact site74 s running
  · exact site75 s running
  · exact site76 s running (reserve (by decide))
  · exact site77 s running
  · exact site78 s running
  · exact site79 s running (reserve (by decide))
  · exact site80 s running
  · exact site81 s running
  · exact site82 s running (reserve (by decide))
  · exact site83 s running
  · exact site84 s running
  · exact site85 s running (reserve (by decide))
  · exact site86 s running
  · exact site87 s running
  · exact site88 s running (reserve (by decide))
  · exact site89 s running
  · exact site90 s running
  · exact site91 s running (reserve (by decide))
  · exact site92 s running
  · exact site93 s running (reserve (by decide))
  · exact site94 s running
  · exact site95 s running
  · exact site96 s running
  · exact site97 s running
  · exact site98 s running
  · exact site99 s running
  · exact site100 s running
  · exact site101 s running
  · exact site102 s running
  · exact site103 s running
  · exact site104 s running
  · exact site105 s running (reserve (by decide))
  · exact site106 s running
  · exact site107 s running

end Libp2p.RpcPartial.X86_64
