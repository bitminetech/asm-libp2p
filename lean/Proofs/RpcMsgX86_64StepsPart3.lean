import Proofs.RpcMsgX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcMsg.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site108 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[108]! s = effect 108 s := by
    have op : instructions[108]! = ⟨.mov .q (.reg .r11) (.mem {base := some .r10, disp := 8}), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site109 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[109]! s = effect 109 s := by
    have op : instructions[109]! = ⟨.bin .and .q (.reg .r11) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site110 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[110]! s = effect 110 s := by
    have op : instructions[110]! = ⟨.bin .cmp .q (.reg .r11) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site111 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 626) = true)
    : X86.step instructions[111]! s = effect 111 s := by
    have op : instructions[111]! = ⟨.jcc .e (626), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site112 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[112]! s = effect 112 s := by
    have op : instructions[112]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 88}), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site113 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[113]! s = effect 113 s := by
    have op : instructions[113]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site114 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 17) = true)
    : X86.step instructions[114]! s = effect 114 s := by
    have op : instructions[114]! = ⟨.jcc .ne (17), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site115 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[115]! s = effect 115 s := by
    have op : instructions[115]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site116 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[116]! s = effect 116 s := by
    have op : instructions[116]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 696}), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site117 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[117]! s = effect 117 s := by
    have op : instructions[117]! = ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site118 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 53) = true)
    : X86.step instructions[118]! s = effect 118 s := by
    have op : instructions[118]! = ⟨.jcc .ae (53), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site119 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[119]! s = effect 119 s := by
    have op : instructions[119]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site120 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[120]! s = effect 120 s := by
    have op : instructions[120]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site121 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[121]! s = effect 121 s := by
    have op : instructions[121]! = ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site122 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[122]! s = effect 122 s := by
    have op : instructions[122]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 464}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site123 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[123]! s = effect 123 s := by
    have op : instructions[123]! = ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site124 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[124]! s = effect 124 s := by
    have op : instructions[124]! = ⟨.mov .q (.reg .r8) (.imm 1), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site125 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[125]! s = effect 125 s := by
    have op : instructions[125]! = ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site126 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[126]! s = effect 126 s := by
    have op : instructions[126]! = ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site127 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-27029)) = true)
    : X86.step instructions[127]! s = effect 127 s := by
    have op : instructions[127]! = ⟨.call (.rel (-27029)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site128 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 545) = true)
    : X86.step instructions[128]! s = effect 128 s := by
    have op : instructions[128]! = ⟨.jmp (.rel (545)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site129 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[129]! s = effect 129 s := by
    have op : instructions[129]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1424}), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site130 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[130]! s = effect 130 s := by
    have op : instructions[130]! = ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site131 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[131]! s = effect 131 s := by
    have op : instructions[131]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 1432}), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site132 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[132]! s = effect 132 s := by
    have op : instructions[132]! = ⟨.mov .q (.reg .r8) (.imm 0), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site133 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[133]! s = effect 133 s := by
    have op : instructions[133]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site134 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 511) = true)
    : X86.step instructions[134]! s = effect 134 s := by
    have op : instructions[134]! = ⟨.jcc .e (511), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site135 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[135]! s = effect 135 s := by
    have op : instructions[135]! = ⟨.mov .q (.reg .r11) (.mem {base := some .r9}), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site136 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[136]! s = effect 136 s := by
    have op : instructions[136]! = ⟨.mov .q (.reg .rcx) (.reg .r11), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site137 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[137]! s = effect 137 s := by
    have op : instructions[137]! = ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site138 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[138]! s = effect 138 s := by
    have op : instructions[138]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site139 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 14) = true)
    : X86.step instructions[139]! s = effect 139 s := by
    have op : instructions[139]! = ⟨.jcc .e (14), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site140 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[140]! s = effect 140 s := by
    have op : instructions[140]! = ⟨.bin .add .q (.reg .r9) (.imm 96), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site141 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[141]! s = effect 141 s := by
    have op : instructions[141]! = ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site142 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[142]! s = effect 142 s := by
    have op : instructions[142]! = ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site143 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-40)) = true)
    : X86.step instructions[143]! s = effect 143 s := by
    have op : instructions[143]! = ⟨.jmp (.rel (-40)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect3 (i : Fin 250) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [35, 38, 40, 52, 54, 59, 61, 63, 68, 70, 73, 76, 78, 90, 94, 98, 101, 111, 114, 118, 127, 128, 134, 139, 143, 160, 161, 170, 173, 178, 187, 246] → canonical (destination i.val s) = true)
    (returning : i.val = 249 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 108 ≤ i.val ∧ i.val < 144) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site108 s running
  · exact site109 s running
  · exact site110 s running
  · exact site111 s running (reserve (by decide))
  · exact site112 s running
  · exact site113 s running
  · exact site114 s running (reserve (by decide))
  · exact site115 s running
  · exact site116 s running
  · exact site117 s running
  · exact site118 s running (reserve (by decide))
  · exact site119 s running
  · exact site120 s running
  · exact site121 s running
  · exact site122 s running
  · exact site123 s running
  · exact site124 s running
  · exact site125 s running
  · exact site126 s running
  · exact site127 s running (reserve (by decide))
  · exact site128 s running (reserve (by decide))
  · exact site129 s running
  · exact site130 s running
  · exact site131 s running
  · exact site132 s running
  · exact site133 s running
  · exact site134 s running (reserve (by decide))
  · exact site135 s running
  · exact site136 s running
  · exact site137 s running
  · exact site138 s running
  · exact site139 s running (reserve (by decide))
  · exact site140 s running
  · exact site141 s running
  · exact site142 s running
  · exact site143 s running (reserve (by decide))

end Libp2p.RpcMsg.X86_64
