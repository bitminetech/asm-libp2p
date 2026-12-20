import Proofs.RpcMsgX86_64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcMsg.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem site216 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[216]! s = effect 216 s := by
    have op : instructions[216]! = ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site217 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[217]! s = effect 217 s := by
    have op : instructions[217]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 480}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site218 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[218]! s = effect 218 s := by
    have op : instructions[218]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 488}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site219 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[219]! s = effect 219 s := by
    have op : instructions[219]! = ⟨.mov .q (.mem {base := some .r8}) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site220 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[220]! s = effect 220 s := by
    have op : instructions[220]! = ⟨.mov .q (.reg .r9) (.imm 16), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site221 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[221]! s = effect 221 s := by
    have op : instructions[221]! = ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site222 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[222]! s = effect 222 s := by
    have op : instructions[222]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 104}), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site223 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[223]! s = effect 223 s := by
    have op : instructions[223]! = ⟨.mov .q (.mem {base := some .r8, disp := 16}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site224 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[224]! s = effect 224 s := by
    have op : instructions[224]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site225 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[225]! s = effect 225 s := by
    have op : instructions[225]! = ⟨.mov .q (.mem {base := some .r8, disp := 24}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site226 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[226]! s = effect 226 s := by
    have op : instructions[226]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 472}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site227 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[227]! s = effect 227 s := by
    have op : instructions[227]! = ⟨.mov .q (.mem {base := some .r8, disp := 32}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site228 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[228]! s = effect 228 s := by
    have op : instructions[228]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site229 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[229]! s = effect 229 s := by
    have op : instructions[229]! = ⟨.mov .q (.mem {base := some .r8, disp := 40}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site230 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[230]! s = effect 230 s := by
    have op : instructions[230]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 128}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site231 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[231]! s = effect 231 s := by
    have op : instructions[231]! = ⟨.mov .q (.mem {base := some .r8, disp := 48}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site232 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[232]! s = effect 232 s := by
    have op : instructions[232]! = ⟨.bin .add .q (.reg .r10) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site233 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[233]! s = effect 233 s := by
    have op : instructions[233]! = ⟨.mov .q (.reg .r9) (.imm 0), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site234 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[234]! s = effect 234 s := by
    have op : instructions[234]! = ⟨.bin .sub .q (.reg .r10) (.imm 8), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site235 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[235]! s = effect 235 s := by
    have op : instructions[235]! = ⟨.mov .q (.mem {base := some .r10}) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site236 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[236]! s = effect 236 s := by
    have op : instructions[236]! = ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site237 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[237]! s = effect 237 s := by
    have op : instructions[237]! = ⟨.bin .add .q (.reg .r9) (.imm 56), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site238 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[238]! s = effect 238 s := by
    have op : instructions[238]! = ⟨.lea .q .r8 {base := some .rsp, disp := 208}, 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site239 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[239]! s = effect 239 s := by
    have op : instructions[239]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 128}), 8⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site240 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[240]! s = effect 240 s := by
    have op : instructions[240]! = ⟨.movx .zero .q .b .r11 (.mem {base := some .r8}), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site241 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[241]! s = effect 241 s := by
    have op : instructions[241]! = ⟨.mov .b (.mem {base := some .r9}) (.reg .r11), 3⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site242 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[242]! s = effect 242 s := by
    have op : instructions[242]! = ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site243 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[243]! s = effect 243 s := by
    have op : instructions[243]! = ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site244 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[244]! s = effect 244 s := by
    have op : instructions[244]! = ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site245 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[245]! s = effect 245 s := by
    have op : instructions[245]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site246 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + (-25)) = true)
    : X86.step instructions[246]! s = effect 246 s := by
    have op : instructions[246]! = ⟨.jcc .ne (-25), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site247 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[247]! s = effect 247 s := by
    have op : instructions[247]! = ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site248 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[248]! s = effect 248 s := by
    have op : instructions[248]! = ⟨.bin .add .q (.reg .rsp) (.imm 648), 7⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site249 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[249]! s = effect 249 s := by
    have op : instructions[249]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_rpc_msg_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect6 (i : Fin 250) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [35, 38, 40, 52, 54, 59, 61, 63, 68, 70, 73, 76, 78, 90, 94, 98, 101, 111, 114, 118, 127, 128, 134, 139, 143, 160, 161, 170, 173, 178, 187, 246] → canonical (destination i.val s) = true)
    (returning : i.val = 249 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 216 ≤ i.val ∧ i.val < 250) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 ∨ i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 ∨ i = 246 ∨ i = 247 ∨ i = 248 ∨ i = 249 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site234 s running
  · exact site235 s running
  · exact site236 s running
  · exact site237 s running
  · exact site238 s running
  · exact site239 s running
  · exact site240 s running
  · exact site241 s running
  · exact site242 s running
  · exact site243 s running
  · exact site244 s running
  · exact site245 s running
  · exact site246 s running (reserve (by decide))
  · exact site247 s running
  · exact site248 s running
  · exact site249 s running (returning rfl)

end Libp2p.RpcMsg.X86_64
