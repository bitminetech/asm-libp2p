import Proofs.VarintGetX86_64Terminal

namespace Libp2p.VarintGet.X86_64

open X86
open ShellSize.X86_64 (conditional_branch checked_branch)

def testTenth (s : Cpu) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.regs.get .r10))
    s.undefBit.1 s.flags)).setRip (s.rip + 3)

def maskedTenth (s : Cpu) : Val := Value.trunc .d (Value.trunc .d (s.regs.get .r10) &&& 254)

def maskTenth (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d (maskedTenth s) s.undefBit.1 s.flags)).setReg .d .r10
    (maskedTenth s)).setRip (s.rip + 7)

def compareTenth (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .d (Value.trunc .d (s.regs.get .r10)) 128 s.flags)).setRip (s.rip + 7)

def compareOriginal (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .q (s.regs.get .r11) 10 s.flags)).setRip (s.rip + 4)

theorem tenth_test (s : Cpu) (run : s.ms = none) :
    stepAt 19 s = testTenth s := test_same _ _ _ _ run

theorem tenth_mask (s : Cpu) (run : s.ms = none) :
    stepAt 21 s = maskTenth s := and_d _ _ _ _ run

theorem tenth_compare (s : Cpu) (run : s.ms = none) :
    stepAt 22 s = compareTenth s := cmp_imm _ _ _ _ _ run

theorem original_compare (s : Cpu) (run : s.ms = none) :
    stepAt 24 s = compareOriginal s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.imm 10), 4⟩ s = _
  rw [cmp_imm s .q .r11 10 4 run, ShellSize.X86_64.trunc_quad, ShellSize.X86_64.trunc_quad]
  rfl

theorem tenth_zero_branch (base : Val) (s : Cpu) (run : s.ms = none)
    (pc : s.rip = base + 60) (target : canonical (base + 105) = true) :
    stepAt 20 (testTenth s) =
      (testTenth s).setRip (if Value.isZero .d (Value.trunc .d (s.regs.get .r10))
        then base + 105 else base + 65) := by
  change step ⟨.jcc .e 40, 2⟩ (testTenth s) = _
  rw [conditional_branch _ _ _ _ (show (testTenth s).ms = none from run)]
  have flags : Cc.eval .e (testTenth s).flags =
      Value.isZero .d (Value.trunc .d (s.regs.get .r10)) := rfl
  have next : (testTenth s).rip = base + 63 := by
    change s.rip + 3 = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [flags, next]
  simp only [BitVec.add_assoc]
  split
  · exact checked_branch _ _ target
  · rfl

theorem tenth_bad_branch (base : Val) (s : Cpu) (run : s.ms = none)
    (pc : s.rip = base + 72) (target : canonical (base + 87) = true) :
    stepAt 23 (compareTenth s) =
      (compareTenth s).setRip (if Value.isZero .d
        (Flags.subResult .d (Value.trunc .d (s.regs.get .r10)) 128)
        then base + 81 else base + 87) := by
  change step ⟨.jcc .ne 6, 2⟩ (compareTenth s) = _
  rw [conditional_branch _ _ _ _ (show (compareTenth s).ms = none from run)]
  have flags : Cc.eval .ne (compareTenth s).flags = !Value.isZero .d
    (Flags.subResult .d (Value.trunc .d (s.regs.get .r10)) 128) := rfl
  have next : (compareTenth s).rip = base + 79 := by
    change s.rip + 7 = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [flags, next]
  cases Value.isZero .d (Flags.subResult .d (Value.trunc .d (s.regs.get .r10)) 128)
  · change (compareTenth s).setRipChecked (base + 79 + 2#64 + 6) =
      (compareTenth s).setRip (base + 87)
    simp only [BitVec.add_assoc]
    exact checked_branch _ _ target
  · change (compareTenth s).setRip (base + 79 + 2#64) = (compareTenth s).setRip (base + 81)
    simp only [BitVec.add_assoc]
    rfl

theorem original_branch (base : Val) (s : Cpu) (run : s.ms = none)
    (pc : s.rip = base + 81) (target : canonical (base + 99) = true) :
    stepAt 25 (compareOriginal s) =
      (compareOriginal s).setRip (if s.regs.get .r11 = 10 then base + 99 else base + 87) := by
  change step ⟨.jcc .e 12, 2⟩ (compareOriginal s) = _
  rw [conditional_branch _ _ _ _ (show (compareOriginal s).ms = none from run)]
  have flags : Cc.eval .e (compareOriginal s).flags = decide (s.regs.get .r11 = 10) :=
    equality_flag _ _ _
  have next : (compareOriginal s).rip = base + 85 := by
    change s.rip + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [flags, next]
  simp only [BitVec.add_assoc, decide_eq_true_eq]
  split
  · exact checked_branch _ _ target
  · rfl

theorem tenth_zero_value (byte : BitVec 8) :
    Value.isZero .d (Value.trunc .d (byte.zeroExtend 64)) = decide (byte = 0) := by
  decide +revert +kernel

theorem tenth_kind (byte : BitVec 8) :
    Value.isZero .d (Flags.subResult .d
      (Value.trunc .d (Value.trunc .d (Value.trunc .d (byte.zeroExtend 64) &&& 254))) 128) =
      decide (byte = 128 ∨ byte = 129) := by
  decide +revert +kernel

end Libp2p.VarintGet.X86_64
