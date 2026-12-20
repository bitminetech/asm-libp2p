import Proofs.PeerScoreX86_64Scalar
namespace Libp2p.PeerScore.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site72 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[72]! s = effect 72 s := by
    have op : instructions[72]! = ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site73 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[73]! s = effect 73 s := by
    have op : instructions[73]! = ⟨.muldiv .div .q (.reg .r9), 3⟩ := rfl
    rw [op]
    check_score_step
    simp [ShellClock.X86_64.Linux.divStep, Cpu.setRip, Cpu.mdHi, Cpu.getReg, Regs.get, Value.trunc, Size.mask]
    try simp only [wordMask, BitVec.and_allOnes]
    cases h : Value.divPairU .q s.regs.rdx s.regs.rax s.regs.r9 with
    | none => rfl
    | some pair => cases pair; rfl

theorem site74 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[74]! s = effect 74 s := by
    have op : instructions[74]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site75 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 23) = true)
    : X86.step instructions[75]! s = effect 75 s := by
    have op : instructions[75]! = ⟨.jcc .ns (23), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site76 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[76]! s = effect 76 s := by
    have op : instructions[76]! = ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site77 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[77]! s = effect 77 s := by
    have op : instructions[77]! = ⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩ := rfl
    rw [op]
    exact BehaviourPenalty.X86_64.keepLowBit_step s running

theorem site78 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[78]! s = effect 78 s := by
    have op : instructions[78]! = ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩ := rfl
    rw [op]
    exact BehaviourPenalty.X86_64.shiftHalf_step s running

theorem site79 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[79]! s = effect 79 s := by
    have op : instructions[79]! = ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
    rw [op]
    exact BehaviourPenalty.X86_64.jamLowBit_step s running

theorem site80 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[80]! s = effect 80 s := by
    have op : instructions[80]! = ⟨.vcvtsi2 true true .x0 .rax, 5⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site81 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[81]! s = effect 81 s := by
    have op : instructions[81]! = ⟨.varith .add .q .x0 .x0, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site82 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 5) = true)
    : X86.step instructions[82]! s = effect 82 s := by
    have op : instructions[82]! = ⟨.jmp (.rel (5)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site83 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[83]! s = effect 83 s := by
    have op : instructions[83]! = ⟨.vcvtsi2 true true .x0 .rax, 5⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site84 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[84]! s = effect 84 s := by
    have op : instructions[84]! = ⟨.vmovsld .q .x1 {base := some .r11, disp := 24}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site85 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[85]! s = effect 85 s := by
    have op : instructions[85]! = ⟨.vcomis false .q .x0 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site86 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 8) = true)
    : X86.step instructions[86]! s = effect 86 s := by
    have op : instructions[86]! = ⟨.jcc .p (8), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site87 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 12) = true)
    : X86.step instructions[87]! s = effect 87 s := by
    have op : instructions[87]! = ⟨.jcc .ne (12), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site88 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[88]! s = effect 88 s := by
    have op : instructions[88]! = ⟨.vbin .orpd .x0 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site89 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 10) = true)
    : X86.step instructions[89]! s = effect 89 s := by
    have op : instructions[89]! = ⟨.jmp (.rel (10)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site90 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[90]! s = effect 90 s := by
    have op : instructions[90]! = ⟨.varith .add .q .x0 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site91 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 4) = true)
    : X86.step instructions[91]! s = effect 91 s := by
    have op : instructions[91]! = ⟨.jmp (.rel (4)), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site92 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[92]! s = effect 92 s := by
    have op : instructions[92]! = ⟨.vminmax false .q .x0 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site93 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[93]! s = effect 93 s := by
    have op : instructions[93]! = ⟨.vmovsld .q .x4 {base := some .r11, disp := 8}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site94 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[94]! s = effect 94 s := by
    have op : instructions[94]! = ⟨.varith .mul .q .x0 .x4, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site95 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[95]! s = effect 95 s := by
    have op : instructions[95]! = ⟨.varith .add .q .x2 .x0, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site96 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[96]! s = effect 96 s := by
    have op : instructions[96]! = ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .r11, disp := 88}), 4⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site97 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 40) = true)
    : X86.step instructions[97]! s = effect 97 s := by
    have op : instructions[97]! = ⟨.jcc .be (40), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site98 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[98]! s = effect 98 s := by
    have op : instructions[98]! = ⟨.vmovsld .q .x0 {base := some .r10, disp := 32}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site99 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[99]! s = effect 99 s := by
    have op : instructions[99]! = ⟨.vmovsld .q .x1 {base := some .r11, disp := 72}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site100 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[100]! s = effect 100 s := by
    have op : instructions[100]! = ⟨.vcomis false .q .x1 .x0, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site101 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 22) = true)
    : X86.step instructions[101]! s = effect 101 s := by
    have op : instructions[101]! = ⟨.jcc .be (22), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site102 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[102]! s = effect 102 s := by
    have op : instructions[102]! = ⟨.varith .sub .q .x1 .x0, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site103 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[103]! s = effect 103 s := by
    have op : instructions[103]! = ⟨.varith .mul .q .x1 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site104 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[104]! s = effect 104 s := by
    have op : instructions[104]! = ⟨.vmovsld .q .x4 {base := some .r11, disp := 56}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site105 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[105]! s = effect 105 s := by
    have op : instructions[105]! = ⟨.varith .mul .q .x1 .x4, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site106 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[106]! s = effect 106 s := by
    have op : instructions[106]! = ⟨.varith .add .q .x2 .x1, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site107 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[107]! s = effect 107 s := by
    have op : instructions[107]! = ⟨.vmovsld .q .x0 {base := some .r10, disp := 24}, 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect2 (i : Fin 182) (s : Cpu) (running : s.ms = none)
    (mask : BehaviourPenalty.X86_64.Masked s)
    (reserve : i.val ∈ [16, 22, 28, 36, 42, 53, 64, 69, 75, 82, 86, 87, 89, 91, 97, 101, 126, 131, 134, 135, 137, 139, 149, 154, 164, 170] → canonical (destination i.val s) = true)
    (returning : i.val = 181 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 72 ≤ i.val ∧ i.val < 108) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site72 s running
  · exact site73 s running
  · exact site74 s running
  · exact site75 s running (reserve (by decide))
  · exact site76 s running
  · exact site77 s running
  · exact site78 s running
  · exact site79 s running
  · exact site80 s running mask
  · exact site81 s running mask
  · exact site82 s running (reserve (by decide))
  · exact site83 s running mask
  · exact site84 s running
  · exact site85 s running mask
  · exact site86 s running (reserve (by decide))
  · exact site87 s running (reserve (by decide))
  · exact site88 s running mask
  · exact site89 s running (reserve (by decide))
  · exact site90 s running mask
  · exact site91 s running (reserve (by decide))
  · exact site92 s running mask
  · exact site93 s running
  · exact site94 s running mask
  · exact site95 s running mask
  · exact site96 s running
  · exact site97 s running (reserve (by decide))
  · exact site98 s running
  · exact site99 s running
  · exact site100 s running mask
  · exact site101 s running (reserve (by decide))
  · exact site102 s running mask
  · exact site103 s running mask
  · exact site104 s running
  · exact site105 s running mask
  · exact site106 s running mask
  · exact site107 s running

end Libp2p.PeerScore.X86_64
