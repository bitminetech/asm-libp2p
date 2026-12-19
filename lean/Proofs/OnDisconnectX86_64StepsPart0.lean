import Proofs.OnDisconnectX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.OnDisconnect.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site0 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[0]! s = effect 0 s := by
    have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site1 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[1]! s = effect 1 s := by
    have op : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdi), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site2 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[2]! s = effect 2 s := by
    have op : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site3 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[3]! s = effect 3 s := by
    have op : instructions[3]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site4 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[4]! s = effect 4 s := by
    have op : instructions[4]! = ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site5 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[5]! s = effect 5 s := by
    have op : instructions[5]! = ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site6 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-25330)) = true)
    : X86.step instructions[6]! s = effect 6 s := by
    have op : instructions[6]! = ⟨.call (.rel (-25330)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site7 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[7]! s = effect 7 s := by
    have op : instructions[7]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 148) = true)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.jcc .e (148), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.mov .q (.reg .r8) (.mem {base := some .r8, disp := 8}), 4⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.mov .q (.reg .r9) (.imm 1680), 7⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.imulr .q .r8 (.reg .r9) none, 4⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1296}), 7⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.bin .add .q (.reg .r8) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.shift .shl .q (.reg .r9) (.imm8 32), 4⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.shift .shr .q (.reg .r9) (.imm8 32), 4⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.mov .q (.reg .r9) (.imm 7), 7⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r9), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 5156) = true)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.call (.rel (5156)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site31 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 5) = true)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.jcc .ne (5), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site32 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site33 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[33]! s = effect 33 s := by
    have op : instructions[33]! = ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site34 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[34]! s = effect 34 s := by
    have op : instructions[34]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site35 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[35]! s = effect 35 s := by
    have op : instructions[35]! = ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site36 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[36]! s = effect 36 s := by
    have op : instructions[36]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site37 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site38 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 246) = true)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.call (.rel (246)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-77)) = true)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.jcc .ne (-77), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site43 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_on_disconnect_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect0 (i : Fin 45) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [6, 9, 28, 31, 38, 41] → canonical (destination i.val s) = true)
    (returning : i.val = 44 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 0 ≤ i.val ∧ i.val < 45) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site0 s running
  · exact site1 s running
  · exact site2 s running
  · exact site3 s running
  · exact site4 s running
  · exact site5 s running
  · exact site6 s running (reserve (by decide))
  · exact site7 s running
  · exact site8 s running
  · exact site9 s running (reserve (by decide))
  · exact site10 s running
  · exact site11 s running
  · exact site12 s running
  · exact site13 s running
  · exact site14 s running
  · exact site15 s running
  · exact site16 s running
  · exact site17 s running
  · exact site18 s running
  · exact site19 s running
  · exact site20 s running
  · exact site21 s running
  · exact site22 s running
  · exact site23 s running
  · exact site24 s running
  · exact site25 s running
  · exact site26 s running
  · exact site27 s running
  · exact site28 s running (reserve (by decide))
  · exact site29 s running
  · exact site30 s running
  · exact site31 s running (reserve (by decide))
  · exact site32 s running
  · exact site33 s running
  · exact site34 s running
  · exact site35 s running
  · exact site36 s running
  · exact site37 s running
  · exact site38 s running (reserve (by decide))
  · exact site39 s running
  · exact site40 s running
  · exact site41 s running (reserve (by decide))
  · exact site42 s running
  · exact site43 s running
  · exact site44 s running (returning rfl)

end Libp2p.OnDisconnect.X86_64
