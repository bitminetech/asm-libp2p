import Proofs.PeerScoreX86_64Scalar
namespace Libp2p.PeerScore.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site36 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-210)) = true)
    : X86.step instructions[36]! s = effect 36 s := by
    have op : instructions[36]! = ⟨.call (.rel (-210)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site37 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site38 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 88}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 345) = true)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.jcc .e (345), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site43 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site45 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[45]! s = effect 45 s := by
    have op : instructions[45]! = ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site46 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[46]! s = effect 46 s := by
    have op : instructions[46]! = ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site47 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[47]! s = effect 47 s := by
    have op : instructions[47]! = ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site48 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[48]! s = effect 48 s := by
    have op : instructions[48]! = ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site49 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[49]! s = effect 49 s := by
    have op : instructions[49]! = ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site50 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site52 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site53 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-29486)) = true)
    : X86.step instructions[53]! s = effect 53 s := by
    have op : instructions[53]! = ⟨.call (.rel (-29486)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site54 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[54]! s = effect 54 s := by
    have op : instructions[54]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site55 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[55]! s = effect 55 s := by
    have op : instructions[55]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site56 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[56]! s = effect 56 s := by
    have op : instructions[56]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site57 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[57]! s = effect 57 s := by
    have op : instructions[57]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 88}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site58 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[58]! s = effect 58 s := by
    have op : instructions[58]! = ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site59 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[59]! s = effect 59 s := by
    have op : instructions[59]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site60 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[60]! s = effect 60 s := by
    have op : instructions[60]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site61 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[61]! s = effect 61 s := by
    have op : instructions[61]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site62 (s : Cpu) (running : s.ms = none) (mask : BehaviourPenalty.X86_64.Masked s)
    : X86.step instructions[62]! s = effect 62 s := by
    have op : instructions[62]! = ⟨.vbin .xorpd .x2 .x2, 4⟩ := rfl
    rw [op]
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,BehaviourPenalty.X86_64.masked_simd _ mask]
    simp [effect,arith,toFloat,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide,show VBinKind.xorpd.isMinMax = false by decide] <;> rfl

theorem site63 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[63]! s = effect 63 s := by
    have op : instructions[63]! = ⟨.bin .test .q (.mem {base := some .r10}) (.imm 2), 7⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site64 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 6 + 154) = true)
    : X86.step instructions[64]! s = effect 64 s := by
    have op : instructions[64]! = ⟨.jcc .e (154), 6⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site65 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[65]! s = effect 65 s := by
    have op : instructions[65]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp}), 4⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site66 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[66]! s = effect 66 s := by
    have op : instructions[66]! = ⟨.bin .sub .q (.reg .r8) (.mem {base := some .r10, disp := 8}), 4⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site67 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[67]! s = effect 67 s := by
    have op : instructions[67]! = ⟨.mov .q (.reg .r9) (.mem {base := some .r11, disp := 16}), 4⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site68 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[68]! s = effect 68 s := by
    have op : instructions[68]! = ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site69 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 2 + 6) = true)
    : X86.step instructions[69]! s = effect 69 s := by
    have op : instructions[69]! = ⟨.jcc .ne (6), 2⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site70 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[70]! s = effect 70 s := by
    have op : instructions[70]! = ⟨.mov .d (.reg .r9) (.imm 1), 6⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site71 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[71]! s = effect 71 s := by
    have op : instructions[71]! = ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_score_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem instructionEffect1 (i : Fin 182) (s : Cpu) (running : s.ms = none)
    (mask : BehaviourPenalty.X86_64.Masked s)
    (reserve : i.val ∈ [16, 22, 28, 36, 42, 53, 64, 69, 75, 82, 86, 87, 89, 91, 97, 101, 126, 131, 134, 135, 137, 139, 149, 154, 164, 170] → canonical (destination i.val s) = true)
    (returning : i.val = 181 → canonical (s.mem.readSize .q s.regs.rsp) = true) (range : 36 ≤ i.val ∧ i.val < 72) :
    X86.step instructions[i.val]! s = effect i s := by
  have idx : i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site36 s running (reserve (by decide))
  · exact site37 s running
  · exact site38 s running
  · exact site39 s running
  · exact site40 s running
  · exact site41 s running
  · exact site42 s running (reserve (by decide))
  · exact site43 s running
  · exact site44 s running
  · exact site45 s running
  · exact site46 s running
  · exact site47 s running
  · exact site48 s running
  · exact site49 s running
  · exact site50 s running
  · exact site51 s running
  · exact site52 s running
  · exact site53 s running (reserve (by decide))
  · exact site54 s running
  · exact site55 s running
  · exact site56 s running
  · exact site57 s running
  · exact site58 s running
  · exact site59 s running
  · exact site60 s running
  · exact site61 s running
  · exact site62 s running mask
  · exact site63 s running
  · exact site64 s running (reserve (by decide))
  · exact site65 s running
  · exact site66 s running
  · exact site67 s running
  · exact site68 s running
  · exact site69 s running (reserve (by decide))
  · exact site70 s running
  · exact site71 s running

end Libp2p.PeerScore.X86_64
