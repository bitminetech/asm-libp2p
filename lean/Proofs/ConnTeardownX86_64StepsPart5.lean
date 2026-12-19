import Proofs.ConnTeardownX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnTeardown.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site180 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[180]! s = effect 180 s := by
    have op : instructions[180]! = ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site181 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 53) = true)
    : X86.step instructions[181]! s = effect 181 s := by
    have op : instructions[181]! = ⟨.jcc .ne (53), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site182 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[182]! s = effect 182 s := by
    have op : instructions[182]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site183 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[183]! s = effect 183 s := by
    have op : instructions[183]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 8}), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site184 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[184]! s = effect 184 s := by
    have op : instructions[184]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rcx, disp := 16}), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site185 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[185]! s = effect 185 s := by
    have op : instructions[185]! = ⟨.bin .add .q (.reg .rcx) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site186 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[186]! s = effect 186 s := by
    have op : instructions[186]! = ⟨.bin .add .q (.reg .rcx) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site187 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[187]! s = effect 187 s := by
    have op : instructions[187]! = ⟨.bin .sub .q (.reg .rcx) (.imm 32), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site188 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[188]! s = effect 188 s := by
    have op : instructions[188]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site189 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[189]! s = effect 189 s := by
    have op : instructions[189]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site190 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[190]! s = effect 190 s := by
    have op : instructions[190]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site191 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[191]! s = effect 191 s := by
    have op : instructions[191]! = ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 24}), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site192 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[192]! s = effect 192 s := by
    have op : instructions[192]! = ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site193 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[193]! s = effect 193 s := by
    have op : instructions[193]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site194 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[194]! s = effect 194 s := by
    have op : instructions[194]! = ⟨.mov .q (.mem {base := some .rcx, disp := 24}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site195 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[195]! s = effect 195 s := by
    have op : instructions[195]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site196 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[196]! s = effect 196 s := by
    have op : instructions[196]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site197 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[197]! s = effect 197 s := by
    have op : instructions[197]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site198 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[198]! s = effect 198 s := by
    have op : instructions[198]! = ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := 128}), 7⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site199 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[199]! s = effect 199 s := by
    have op : instructions[199]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site200 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[200]! s = effect 200 s := by
    have op : instructions[200]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site201 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-115184)) = true)
    : X86.step instructions[201]! s = effect 201 s := by
    have op : instructions[201]! = ⟨.call (.rel (-115184)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site202 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[202]! s = effect 202 s := by
    have op : instructions[202]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site203 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[203]! s = effect 203 s := by
    have op : instructions[203]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site204 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[204]! s = effect 204 s := by
    have op : instructions[204]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site205 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[205]! s = effect 205 s := by
    have op : instructions[205]! = ⟨.mov .q (.reg .r9) (.imm 0), 7⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site206 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[206]! s = effect 206 s := by
    have op : instructions[206]! = ⟨.mov .q (.mem {base := some .r8, disp := 128}) (.reg .r9), 7⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site207 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[207]! s = effect 207 s := by
    have op : instructions[207]! = ⟨.mov .q (.mem {base := some .r8, disp := 136}) (.reg .r9), 7⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site208 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[208]! s = effect 208 s := by
    have op : instructions[208]! = ⟨.mov .q (.mem {base := some .r8, disp := 152}) (.reg .r9), 7⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site209 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[209]! s = effect 209 s := by
    have op : instructions[209]! = ⟨.mov .q (.mem {base := some .r8, disp := 1624}) (.reg .r9), 7⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site210 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[210]! s = effect 210 s := by
    have op : instructions[210]! = ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site211 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[211]! s = effect 211 s := by
    have op : instructions[211]! = ⟨.bin .add .q (.reg .rsp) (.imm 248), 7⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site212 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[212]! s = effect 212 s := by
    have op : instructions[212]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_conn_teardown_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect5 (i : Fin 213) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [14, 58, 69, 72, 87, 88, 91, 109, 112, 115, 140, 141, 160, 161, 166, 170, 179, 181, 201] → canonical (destination i.val s) = true)
    (returning : i.val = 212 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 180 ≤ i.val ∧ i.val < 213) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 ∨ i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site180 s running
  · exact site181 s running (reserve (by decide))
  · exact site182 s running
  · exact site183 s running
  · exact site184 s running
  · exact site185 s running
  · exact site186 s running
  · exact site187 s running
  · exact site188 s running
  · exact site189 s running
  · exact site190 s running
  · exact site191 s running
  · exact site192 s running
  · exact site193 s running
  · exact site194 s running
  · exact site195 s running
  · exact site196 s running
  · exact site197 s running
  · exact site198 s running
  · exact site199 s running
  · exact site200 s running
  · exact site201 s running (reserve (by decide))
  · exact site202 s running
  · exact site203 s running
  · exact site204 s running
  · exact site205 s running
  · exact site206 s running
  · exact site207 s running
  · exact site208 s running
  · exact site209 s running
  · exact site210 s running
  · exact site211 s running
  · exact site212 s running (returning rfl)

end Libp2p.ConnTeardown.X86_64
