import Proofs.ConnTeardownX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnTeardown.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site108 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[108]! s = effect 108 s := by
    have op : instructions[108]! = ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site109 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 382) = true)
    : X86.step instructions[109]! s = effect 109 s := by
    have op : instructions[109]! = ⟨.jcc .ne (382), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site110 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[110]! s = effect 110 s := by
    have op : instructions[110]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site111 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[111]! s = effect 111 s := by
    have op : instructions[111]! = ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site112 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-82830)) = true)
    : X86.step instructions[112]! s = effect 112 s := by
    have op : instructions[112]! = ⟨.call (.rel (-82830)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site113 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[113]! s = effect 113 s := by
    have op : instructions[113]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site114 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[114]! s = effect 114 s := by
    have op : instructions[114]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 0), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site115 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 114) = true)
    : X86.step instructions[115]! s = effect 115 s := by
    have op : instructions[115]! = ⟨.jcc .e (114), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site116 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[116]! s = effect 116 s := by
    have op : instructions[116]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site117 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[117]! s = effect 117 s := by
    have op : instructions[117]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site118 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[118]! s = effect 118 s := by
    have op : instructions[118]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1296}), 7⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site119 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[119]! s = effect 119 s := by
    have op : instructions[119]! = ⟨.mov .q (.reg .r10) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site120 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[120]! s = effect 120 s := by
    have op : instructions[120]! = ⟨.bin .sub .q (.reg .r10) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site121 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[121]! s = effect 121 s := by
    have op : instructions[121]! = ⟨.mov .q (.reg .r9) (.imm 7280992178), 10⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site122 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[122]! s = effect 122 s := by
    have op : instructions[122]! = ⟨.imulr .q .r10 (.reg .r9) none, 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site123 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[123]! s = effect 123 s := by
    have op : instructions[123]! = ⟨.shift .shl .q (.reg .r10) (.imm8 27), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site124 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[124]! s = effect 124 s := by
    have op : instructions[124]! = ⟨.shift .shr .q (.reg .r10) (.imm8 32), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site125 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[125]! s = effect 125 s := by
    have op : instructions[125]! = ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site126 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[126]! s = effect 126 s := by
    have op : instructions[126]! = ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site127 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[127]! s = effect 127 s := by
    have op : instructions[127]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 8}), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site128 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[128]! s = effect 128 s := by
    have op : instructions[128]! = ⟨.bin .and .q (.reg .r9) (.imm 1), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site129 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[129]! s = effect 129 s := by
    have op : instructions[129]! = ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 72}), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site130 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[130]! s = effect 130 s := by
    have op : instructions[130]! = ⟨.bin .and .q (.reg .r10) (.imm 18446744073709551614), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site131 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[131]! s = effect 131 s := by
    have op : instructions[131]! = ⟨.bin .or .q (.reg .r10) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site132 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[132]! s = effect 132 s := by
    have op : instructions[132]! = ⟨.mov .q (.mem {base := some .r8, disp := 72}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site133 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[133]! s = effect 133 s := by
    have op : instructions[133]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 48}), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site134 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[134]! s = effect 134 s := by
    have op : instructions[134]! = ⟨.mov .q (.mem {base := some .r8, disp := 96}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site135 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[135]! s = effect 135 s := by
    have op : instructions[135]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 56}), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site136 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[136]! s = effect 136 s := by
    have op : instructions[136]! = ⟨.mov .q (.mem {base := some .r8, disp := 104}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site137 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[137]! s = effect 137 s := by
    have op : instructions[137]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 32}), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site138 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[138]! s = effect 138 s := by
    have op : instructions[138]! = ⟨.mov .q (.mem {base := some .r8, disp := 112}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site139 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[139]! s = effect 139 s := by
    have op : instructions[139]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site140 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-58470)) = true)
    : X86.step instructions[140]! s = effect 140 s := by
    have op : instructions[140]! = ⟨.call (.rel (-58470)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site141 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 242) = true)
    : X86.step instructions[141]! s = effect 141 s := by
    have op : instructions[141]! = ⟨.jmp (.rel (242)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site142 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[142]! s = effect 142 s := by
    have op : instructions[142]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site143 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[143]! s = effect 143 s := by
    have op : instructions[143]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect3 (i : Fin 213) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [14, 58, 69, 72, 87, 88, 91, 109, 112, 115, 140, 141, 160, 161, 166, 170, 179, 181, 201] → canonical (destination i.val s) = true)
    (returning : i.val = 212 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 108 ≤ i.val ∧ i.val < 144) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site108 s running
  · exact site109 s running (reserve (by decide))
  · exact site110 s running
  · exact site111 s running
  · exact site112 s running (reserve (by decide))
  · exact site113 s running
  · exact site114 s running
  · exact site115 s running (reserve (by decide))
  · exact site116 s running
  · exact site117 s running
  · exact site118 s running
  · exact site119 s running
  · exact site120 s running
  · exact site121 s running
  · exact site122 s running
  · exact site123 s running
  · exact site124 s running
  · exact site125 s running
  · exact site126 s running
  · exact site127 s running
  · exact site128 s running
  · exact site129 s running
  · exact site130 s running
  · exact site131 s running
  · exact site132 s running
  · exact site133 s running
  · exact site134 s running
  · exact site135 s running
  · exact site136 s running
  · exact site137 s running
  · exact site138 s running
  · exact site139 s running
  · exact site140 s running (reserve (by decide))
  · exact site141 s running (reserve (by decide))
  · exact site142 s running
  · exact site143 s running

end Libp2p.ConnTeardown.X86_64
