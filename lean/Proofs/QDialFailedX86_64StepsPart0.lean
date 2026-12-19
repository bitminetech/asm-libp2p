import Proofs.QDialFailedX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.QDialFailed.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site0 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[0]! s = effect 0 s := by
    have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site1 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[1]! s = effect 1 s := by
    have op : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdi), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site2 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[2]! s = effect 2 s := by
    have op : instructions[2]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site3 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[3]! s = effect 3 s := by
    have op : instructions[3]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site4 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[4]! s = effect 4 s := by
    have op : instructions[4]! = ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site5 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[5]! s = effect 5 s := by
    have op : instructions[5]! = ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site6 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-81522)) = true)
    : X86.step instructions[6]! s = effect 6 s := by
    have op : instructions[6]! = ⟨.call (.rel (-81522)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site7 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[7]! s = effect 7 s := by
    have op : instructions[7]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 97) = true)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.jcc .e (97), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := 8}), 4⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.bin .and .q (.reg .r10) (.imm 1024), 7⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 72) = true)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.jcc .e (72), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.mov .q (.reg .r9) (.mem {base := some .r8}), 3⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.shift .shr .q (.reg .r9) (.imm8 32), 4⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.bin .cmp .q (.reg .r9) (.imm 1), 4⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 59) = true)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.jcc .ne (59), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-1334)) = true)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.call (.rel (-1334)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 31345) = true)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.call (.rel (31345)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site31 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-56414)) = true)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.call (.rel (-56414)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site32 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site33 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[33]! s = effect 33 s := by
    have op : instructions[33]! = ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site34 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[34]! s = effect 34 s := by
    have op : instructions[34]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_q_dial_failed_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect0 (i : Fin 35) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [6, 9, 15, 19, 23, 28, 31] → canonical (destination i.val s) = true)
    (returning : i.val = 34 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 0 ≤ i.val ∧ i.val < 35) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site15 s running (reserve (by decide))
  · exact site16 s running
  · exact site17 s running
  · exact site18 s running
  · exact site19 s running (reserve (by decide))
  · exact site20 s running
  · exact site21 s running
  · exact site22 s running
  · exact site23 s running (reserve (by decide))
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
  · exact site34 s running (returning rfl)

end Libp2p.QDialFailed.X86_64
