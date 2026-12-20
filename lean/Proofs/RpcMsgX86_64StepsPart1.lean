import Proofs.RpcMsgX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcMsg.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site36 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[36]! s = effect 36 s := by
    have op : instructions[36]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 144}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site37 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site38 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 182) = true)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.jcc .e (182), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.bin .cmp .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 1003) = true)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.jcc .ne (1003), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site43 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 184}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.bin .sub .q (.reg .r9) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site45 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[45]! s = effect 45 s := by
    have op : instructions[45]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site46 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[46]! s = effect 46 s := by
    have op : instructions[46]! = ⟨.bin .add .q (.reg .r10) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site47 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[47]! s = effect 47 s := by
    have op : instructions[47]! = ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .r10), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site48 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[48]! s = effect 48 s := by
    have op : instructions[48]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 152}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site49 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[49]! s = effect 49 s := by
    have op : instructions[49]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 160}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site50 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 168}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.bin .cmp .q (.reg .r9) (.imm 4), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site52 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 39) = true)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.jcc .ne (39), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site53 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[53]! s = effect 53 s := by
    have op : instructions[53]! = ⟨.bin .cmp .q (.reg .r10) (.imm 2), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site54 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + (-157)) = true)
    : X86.step instructions[54]! s = effect 54 s := by
    have op : instructions[54]! = ⟨.jcc .ne (-157), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site55 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[55]! s = effect 55 s := by
    have op : instructions[55]! = ⟨.bin .add .q (.reg .r8) (.reg .r11), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site56 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[56]! s = effect 56 s := by
    have op : instructions[56]! = ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site57 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[57]! s = effect 57 s := by
    have op : instructions[57]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 176}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site58 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[58]! s = effect 58 s := by
    have op : instructions[58]! = ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .r11), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site59 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-186)) = true)
    : X86.step instructions[59]! s = effect 59 s := by
    have op : instructions[59]! = ⟨.jmp (.rel (-186)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site60 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[60]! s = effect 60 s := by
    have op : instructions[60]! = ⟨.bin .cmp .q (.reg .r9) (.imm 2), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site61 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 36) = true)
    : X86.step instructions[61]! s = effect 61 s := by
    have op : instructions[61]! = ⟨.jcc .ne (36), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site62 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[62]! s = effect 62 s := by
    have op : instructions[62]! = ⟨.bin .cmp .q (.reg .r10) (.imm 2), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site63 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + (-202)) = true)
    : X86.step instructions[63]! s = effect 63 s := by
    have op : instructions[63]! = ⟨.jcc .ne (-202), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site64 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[64]! s = effect 64 s := by
    have op : instructions[64]! = ⟨.bin .add .q (.reg .r8) (.reg .r11), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site65 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[65]! s = effect 65 s := by
    have op : instructions[65]! = ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site66 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[66]! s = effect 66 s := by
    have op : instructions[66]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 176}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site67 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[67]! s = effect 67 s := by
    have op : instructions[67]! = ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r11), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site68 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-228)) = true)
    : X86.step instructions[68]! s = effect 68 s := by
    have op : instructions[68]! = ⟨.jmp (.rel (-228)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site69 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[69]! s = effect 69 s := by
    have op : instructions[69]! = ⟨.bin .cmp .q (.reg .r9) (.imm 7), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site70 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + (-238)) = true)
    : X86.step instructions[70]! s = effect 70 s := by
    have op : instructions[70]! = ⟨.jcc .ae (-238), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site71 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[71]! s = effect 71 s := by
    have op : instructions[71]! = ⟨.mov .q (.reg .r11) (.imm 1), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect1 (i : Fin 250) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [35, 38, 40, 52, 54, 59, 61, 63, 68, 70, 73, 76, 78, 90, 94, 98, 101, 111, 114, 118, 127, 128, 134, 139, 143, 160, 161, 170, 173, 178, 187, 246] → canonical (destination i.val s) = true)
    (returning : i.val = 249 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 36 ≤ i.val ∧ i.val < 72) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site36 s running
  · exact site37 s running
  · exact site38 s running (reserve (by decide))
  · exact site39 s running
  · exact site40 s running (reserve (by decide))
  · exact site41 s running
  · exact site42 s running
  · exact site43 s running
  · exact site44 s running
  · exact site45 s running
  · exact site46 s running
  · exact site47 s running
  · exact site48 s running
  · exact site49 s running
  · exact site50 s running
  · exact site51 s running
  · exact site52 s running (reserve (by decide))
  · exact site53 s running
  · exact site54 s running (reserve (by decide))
  · exact site55 s running
  · exact site56 s running
  · exact site57 s running
  · exact site58 s running
  · exact site59 s running (reserve (by decide))
  · exact site60 s running
  · exact site61 s running (reserve (by decide))
  · exact site62 s running
  · exact site63 s running (reserve (by decide))
  · exact site64 s running
  · exact site65 s running
  · exact site66 s running
  · exact site67 s running
  · exact site68 s running (reserve (by decide))
  · exact site69 s running
  · exact site70 s running (reserve (by decide))
  · exact site71 s running

end Libp2p.RpcMsg.X86_64
