import Proofs.PeerScoreX86_64Scalar
namespace Libp2p.PeerScore.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site108 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[108]! s = effect 108 s := by
    have op : instructions[108]! = ⟨.vmovsld .q .x4 {base := some .r11, disp := 32}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site109 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[109]! s = effect 109 s := by
    have op : instructions[109]! = ⟨.varith .mul .q .x0 .x4, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site110 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[110]! s = effect 110 s := by
    have op : instructions[110]! = ⟨.varith .add .q .x2 .x0, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site111 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[111]! s = effect 111 s := by
    have op : instructions[111]! = ⟨.vmovsld .q .x0 {base := some .r10, disp := 40}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site112 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[112]! s = effect 112 s := by
    have op : instructions[112]! = ⟨.vmovsld .q .x4 {base := some .r11, disp := 104}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site113 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[113]! s = effect 113 s := by
    have op : instructions[113]! = ⟨.varith .mul .q .x0 .x4, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site114 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[114]! s = effect 114 s := by
    have op : instructions[114]! = ⟨.varith .add .q .x2 .x0, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site115 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[115]! s = effect 115 s := by
    have op : instructions[115]! = ⟨.vmovsld .q .x0 {base := some .r10, disp := 48}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site116 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[116]! s = effect 116 s := by
    have op : instructions[116]! = ⟨.varith .mul .q .x0 .x0, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site117 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[117]! s = effect 117 s := by
    have op : instructions[117]! = ⟨.vmovsld .q .x4 {base := some .r11, disp := 120}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site118 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[118]! s = effect 118 s := by
    have op : instructions[118]! = ⟨.varith .mul .q .x0 .x4, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site119 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[119]! s = effect 119 s := by
    have op : instructions[119]! = ⟨.varith .add .q .x2 .x0, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site120 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[120]! s = effect 120 s := by
    have op : instructions[120]! = ⟨.vmovsld .q .x4 {base := some .r11}, 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site121 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[121]! s = effect 121 s := by
    have op : instructions[121]! = ⟨.varith .mul .q .x2 .x4, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site122 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[122]! s = effect 122 s := by
    have op : instructions[122]! = ⟨.vmovsld .q .x0 {base := some .rsp, disp := 32}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site123 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[123]! s = effect 123 s := by
    have op : instructions[123]! = ⟨.varith .add .q .x0 .x2, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site124 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[124]! s = effect 124 s := by
    have op : instructions[124]! = ⟨.vmovsst .q {base := some .rsp, disp := 32} .x0, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site125 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[125]! s = effect 125 s := by
    have op : instructions[125]! = ⟨.un .inc .q (.reg .r12), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site126 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-427)) = true)
    : X86.step instructions[126]! s = effect 126 s := by
    have op : instructions[126]! = ⟨.jmp (.rel (-427)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site127 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[127]! s = effect 127 s := by
    have op : instructions[127]! = ⟨.vmovsld .q .x0 {base := some .rsp, disp := 32}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site128 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[128]! s = effect 128 s := by
    have op : instructions[128]! = ⟨.vmovsld .q .x1 {base := some .r15, disp := 1040}, 9⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site129 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[129]! s = effect 129 s := by
    have op : instructions[129]! = ⟨.vbin .xorpd .x2 .x2, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site130 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[130]! s = effect 130 s := by
    have op : instructions[130]! = ⟨.vcomis false .q .x1 .x2, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site131 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 33) = true)
    : X86.step instructions[131]! s = effect 131 s := by
    have op : instructions[131]! = ⟨.jcc .be (33), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site132 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[132]! s = effect 132 s := by
    have op : instructions[132]! = ⟨.vmovsld .q .x3 {base := some .r15, disp := 1040}, 9⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site133 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[133]! s = effect 133 s := by
    have op : instructions[133]! = ⟨.vcomis false .q .x0 .x3, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site134 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 8) = true)
    : X86.step instructions[134]! s = effect 134 s := by
    have op : instructions[134]! = ⟨.jcc .p (8), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site135 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 12) = true)
    : X86.step instructions[135]! s = effect 135 s := by
    have op : instructions[135]! = ⟨.jcc .ne (12), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site136 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[136]! s = effect 136 s := by
    have op : instructions[136]! = ⟨.vbin .orpd .x0 .x3, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site137 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 10) = true)
    : X86.step instructions[137]! s = effect 137 s := by
    have op : instructions[137]! = ⟨.jmp (.rel (10)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site138 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[138]! s = effect 138 s := by
    have op : instructions[138]! = ⟨.varith .add .q .x0 .x3, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site139 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 4) = true)
    : X86.step instructions[139]! s = effect 139 s := by
    have op : instructions[139]! = ⟨.jmp (.rel (4)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site140 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[140]! s = effect 140 s := by
    have op : instructions[140]! = ⟨.vminmax false .q .x0 .x3, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site141 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[141]! s = effect 141 s := by
    have op : instructions[141]! = ⟨.vmovsld .q .x1 {base := some .rbx, disp := 120}, 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site142 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[142]! s = effect 142 s := by
    have op : instructions[142]! = ⟨.vmovsld .q .x4 {base := some .r15, disp := 992}, 9⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site143 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[143]! s = effect 143 s := by
    have op : instructions[143]! = ⟨.varith .mul .q .x1 .x4, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem instructionEffect3 (i : Fin 182) (s : Cpu) (running : s.ms = none)
    (mask : BehaviourPenalty.X86_64.Masked s)
    (reserve : i.val ∈ [16, 22, 28, 36, 42, 53, 64, 69, 75, 82, 86, 87, 89, 91, 97, 101, 126, 131, 134, 135, 137, 139, 149, 154, 164, 170] → canonical (destination i.val s) = true)
    (returning : i.val = 181 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 108 ≤ i.val ∧ i.val < 144) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site108 s running
  · exact site109 s running mask
  · exact site110 s running mask
  · exact site111 s running
  · exact site112 s running
  · exact site113 s running mask
  · exact site114 s running mask
  · exact site115 s running
  · exact site116 s running mask
  · exact site117 s running
  · exact site118 s running mask
  · exact site119 s running mask
  · exact site120 s running
  · exact site121 s running mask
  · exact site122 s running
  · exact site123 s running mask
  · exact site124 s running
  · exact site125 s running
  · exact site126 s running (reserve (by decide))
  · exact site127 s running
  · exact site128 s running
  · exact site129 s running mask
  · exact site130 s running mask
  · exact site131 s running (reserve (by decide))
  · exact site132 s running
  · exact site133 s running mask
  · exact site134 s running (reserve (by decide))
  · exact site135 s running (reserve (by decide))
  · exact site136 s running mask
  · exact site137 s running (reserve (by decide))
  · exact site138 s running mask
  · exact site139 s running (reserve (by decide))
  · exact site140 s running mask
  · exact site141 s running
  · exact site142 s running
  · exact site143 s running mask

end Libp2p.PeerScore.X86_64
