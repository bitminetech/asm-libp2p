import Proofs.PeerScoreX86_64Scalar
namespace Libp2p.PeerScore.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site144 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[144]! s = effect 144 s := by
    have op : instructions[144]! = ⟨.varith .add .q .x0 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site145 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[145]! s = effect 145 s := by
    have op : instructions[145]! = ⟨.vmovsst .q {base := some .rsp, disp := 32} .x0, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site146 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[146]! s = effect 146 s := by
    have op : instructions[146]! = ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site147 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[147]! s = effect 147 s := by
    have op : instructions[147]! = ⟨.lea .q .rsi {base := some .rbx, disp := 96}, 4⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site148 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[148]! s = effect 148 s := by
    have op : instructions[148]! = ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site149 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 137) = true)
    : X86.step instructions[149]! s = effect 149 s := by
    have op : instructions[149]! = ⟨.call (.rel (137)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site150 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[150]! s = effect 150 s := by
    have op : instructions[150]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site151 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[151]! s = effect 151 s := by
    have op : instructions[151]! = ⟨.vmovsld .q .x0 {base := some .rsp, disp := 32}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site152 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[152]! s = effect 152 s := by
    have op : instructions[152]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 1008}), 7⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site153 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[153]! s = effect 153 s := by
    have op : instructions[153]! = ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site154 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 29) = true)
    : X86.step instructions[154]! s = effect 154 s := by
    have op : instructions[154]! = ⟨.jcc .be (29), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site155 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[155]! s = effect 155 s := by
    have op : instructions[155]! = ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site156 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[156]! s = effect 156 s := by
    have op : instructions[156]! = ⟨.vcvtsi2 true true .x1 .rax, 5⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site157 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[157]! s = effect 157 s := by
    have op : instructions[157]! = ⟨.varith .mul .q .x1 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site158 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[158]! s = effect 158 s := by
    have op : instructions[158]! = ⟨.vmovsld .q .x4 {base := some .r15, disp := 1000}, 9⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site159 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[159]! s = effect 159 s := by
    have op : instructions[159]! = ⟨.varith .mul .q .x1 .x4, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site160 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[160]! s = effect 160 s := by
    have op : instructions[160]! = ⟨.varith .add .q .x0 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site161 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[161]! s = effect 161 s := by
    have op : instructions[161]! = ⟨.vmovsld .q .x1 {base := some .rbx, disp := 128}, 8⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site162 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[162]! s = effect 162 s := by
    have op : instructions[162]! = ⟨.vmovsld .q .x2 {base := some .r15, disp := 1024}, 9⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site163 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[163]! s = effect 163 s := by
    have op : instructions[163]! = ⟨.vcomis false .q .x1 .x2, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site164 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 31) = true)
    : X86.step instructions[164]! s = effect 164 s := by
    have op : instructions[164]! = ⟨.jcc .be (31), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site165 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[165]! s = effect 165 s := by
    have op : instructions[165]! = ⟨.varith .sub .q .x1 .x2, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site166 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[166]! s = effect 166 s := by
    have op : instructions[166]! = ⟨.varith .mul .q .x1 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site167 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[167]! s = effect 167 s := by
    have op : instructions[167]! = ⟨.vmovsld .q .x4 {base := some .r15, disp := 1016}, 9⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site168 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[168]! s = effect 168 s := by
    have op : instructions[168]! = ⟨.varith .mul .q .x1 .x4, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site169 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[169]! s = effect 169 s := by
    have op : instructions[169]! = ⟨.varith .add .q .x0 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site170 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 4) = true)
    : X86.step instructions[170]! s = effect 170 s := by
    have op : instructions[170]! = ⟨.jmp (.rel (4)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site171 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[171]! s = effect 171 s := by
    have op : instructions[171]! = ⟨.vbin .xorpd .x0 .x0, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site172 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[172]! s = effect 172 s := by
    have op : instructions[172]! = ⟨.vmovsst .q {base := some .r14} .x0, 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site173 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[173]! s = effect 173 s := by
    have op : instructions[173]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site174 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[174]! s = effect 174 s := by
    have op : instructions[174]! = ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site175 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[175]! s = effect 175 s := by
    have op : instructions[175]! = ⟨.pop .q (.reg .r15), 2⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.popValue, Regs.get, Cpu.readMem, Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site176 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[176]! s = effect 176 s := by
    have op : instructions[176]! = ⟨.pop .q (.reg .r14), 2⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.popValue, Regs.get, Cpu.readMem, Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site177 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[177]! s = effect 177 s := by
    have op : instructions[177]! = ⟨.pop .q (.reg .r13), 2⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.popValue, Regs.get, Cpu.readMem, Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site178 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[178]! s = effect 178 s := by
    have op : instructions[178]! = ⟨.pop .q (.reg .r12), 2⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.popValue, Regs.get, Cpu.readMem, Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site179 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[179]! s = effect 179 s := by
    have op : instructions[179]! = ⟨.pop .q (.reg .rbp), 1⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.popValue, Regs.get, Cpu.readMem, Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect4 (i : Fin 182) (s : Cpu) (running : s.ms = none)
    (mask : BehaviourPenalty.X86_64.Masked s)
    (reserve : i.val ∈ [16, 22, 28, 36, 42, 53, 64, 69, 75, 82, 86, 87, 89, 91, 97, 101, 126, 131, 134, 135, 137, 139, 149, 154, 164, 170] → canonical (destination i.val s) = true)
    (returning : i.val = 181 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 144 ≤ i.val ∧ i.val < 180) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site144 s running mask
  · exact site145 s running
  · exact site146 s running
  · exact site147 s running
  · exact site148 s running
  · exact site149 s running (reserve (by decide))
  · exact site150 s running
  · exact site151 s running
  · exact site152 s running
  · exact site153 s running
  · exact site154 s running (reserve (by decide))
  · exact site155 s running
  · exact site156 s running mask
  · exact site157 s running mask
  · exact site158 s running
  · exact site159 s running mask
  · exact site160 s running mask
  · exact site161 s running
  · exact site162 s running
  · exact site163 s running mask
  · exact site164 s running (reserve (by decide))
  · exact site165 s running mask
  · exact site166 s running mask
  · exact site167 s running
  · exact site168 s running mask
  · exact site169 s running mask
  · exact site170 s running (reserve (by decide))
  · exact site171 s running mask
  · exact site172 s running
  · exact site173 s running
  · exact site174 s running
  · exact site175 s running
  · exact site176 s running
  · exact site177 s running
  · exact site178 s running
  · exact site179 s running

end Libp2p.PeerScore.X86_64
