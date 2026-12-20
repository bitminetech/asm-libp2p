import Proofs.RpcSubX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcSub.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site216 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[216]! s = effect 216 s := by
    have op : instructions[216]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site217 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[217]! s = effect 217 s := by
    have op : instructions[217]! = ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site218 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[218]! s = effect 218 s := by
    have op : instructions[218]! = ⟨.shift .shr .q (.reg .r9) (.imm8 2), 4⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site219 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[219]! s = effect 219 s := by
    have op : instructions[219]! = ⟨.bin .and .q (.reg .r9) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site220 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[220]! s = effect 220 s := by
    have op : instructions[220]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 296}), 7⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site221 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[221]! s = effect 221 s := by
    have op : instructions[221]! = ⟨.bin .sub .q (.reg .r10) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site222 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[222]! s = effect 222 s := by
    have op : instructions[222]! = ⟨.mov .q (.mem {base := some .rsi, disp := 296}) (.reg .r10), 7⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site223 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[223]! s = effect 223 s := by
    have op : instructions[223]! = ⟨.bin .and .q (.reg .r8) (.imm 18446744073709551584), 4⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site224 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[224]! s = effect 224 s := by
    have op : instructions[224]! = ⟨.mov .q (.mem {base := some .rdi}) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site225 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[225]! s = effect 225 s := by
    have op : instructions[225]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 312}), 7⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site226 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[226]! s = effect 226 s := by
    have op : instructions[226]! = ⟨.bin .sub .q (.reg .r9) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site227 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[227]! s = effect 227 s := by
    have op : instructions[227]! = ⟨.mov .q (.mem {base := some .rsi, disp := 312}) (.reg .r9), 7⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site228 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[228]! s = effect 228 s := by
    have op : instructions[228]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site229 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[229]! s = effect 229 s := by
    have op : instructions[229]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := 288}), 7⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site230 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[230]! s = effect 230 s := by
    have op : instructions[230]! = ⟨.bin .or .q (.reg .r8) (.reg .r11), 3⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site231 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[231]! s = effect 231 s := by
    have op : instructions[231]! = ⟨.bin .or .q (.reg .r8) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site232 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[232]! s = effect 232 s := by
    have op : instructions[232]! = ⟨.bin .or .q (.reg .r8) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site233 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[233]! s = effect 233 s := by
    have op : instructions[233]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site234 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 3) = true)
    : X86.step instructions[234]! s = effect 234 s := by
    have op : instructions[234]! = ⟨.jcc .ne (3), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site235 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[235]! s = effect 235 s := by
    have op : instructions[235]! = ⟨.mov .q (.mem {base := some .rsi}) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site236 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[236]! s = effect 236 s := by
    have op : instructions[236]! = ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site237 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[237]! s = effect 237 s := by
    have op : instructions[237]! = ⟨.bin .add .q (.reg .rsp) (.imm 648), 7⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site238 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[238]! s = effect 238 s := by
    have op : instructions[238]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_rpc_sub_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect6 (i : Fin 239) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [34, 37, 39, 51, 53, 58, 60, 62, 64, 67, 69, 71, 74, 76, 80, 83, 85, 97, 101, 105, 108, 111, 118, 121, 125, 147, 149, 150, 155, 157, 160, 163, 180, 191, 203, 208, 213, 234] → canonical (destination i.val s) = true)
    (returning : i.val = 238 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 216 ≤ i.val ∧ i.val < 239) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site216 s running
  · exact site217 s running
  · exact site218 s running
  · exact site219 s running
  · exact site220 s running
  · exact site221 s running
  · exact site222 s running
  · exact site223 s running
  · exact site224 s running
  · exact site225 s running
  · exact site226 s running
  · exact site227 s running
  · exact site228 s running
  · exact site229 s running
  · exact site230 s running
  · exact site231 s running
  · exact site232 s running
  · exact site233 s running
  · exact site234 s running (reserve (by decide))
  · exact site235 s running
  · exact site236 s running
  · exact site237 s running
  · exact site238 s running (returning rfl)

end Libp2p.RpcSub.X86_64
