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
      (Value.trunc .d (Value.trunc .d (Value.trunc .d (Value.trunc .d (byte.zeroExtend 64) &&& 254)))) 128) =
      decide (byte = 128 ∨ byte = 129) := by
  decide +revert +kernel

def tenthBranch (byte : BitVec 8) (original : Val) : Nat :=
  if byte = 0 then 31 else if (byte = 128 ∨ byte = 129) ∧ original = 10 then 29 else 26

def tenthSites (byte : BitVec 8) : List Site :=
  if byte = 0 then [19, 20]
  else if byte = 128 ∨ byte = 129 then [19, 20, 21, 22, 23, 24, 25]
  else [19, 20, 21, 22, 23]

theorem tenth_replay (base : Val) (s : Cpu) (valid : ValidAt base 19 s) (byte : BitVec 8)
    (loadedByte : s.regs.get .r10 = byte.zeroExtend 64)
    (canonicalFinish : canonical (base + 105) = true)
    (canonicalTruncate : canonical (base + 99) = true)
    (canonicalMalformed : canonical (base + 87) = true) :
    let sites := tenthSites byte
    let next := (replay sites s).1
    ValidPath base sites s ∧
      next.rip = base + BitVec.ofNat 64 offsets[(⟨tenthBranch byte (s.regs.get .r11), by
        unfold tenthBranch
        split
        · decide
        · split <;> decide⟩ : Site).val] ∧
      next.mem = s.mem ∧ next.ms = none ∧
      next.regs.get .r8 = s.regs.get .r8 ∧ next.regs.get .r9 = s.regs.get .r9 ∧
      next.regs.get .rdx = s.regs.get .rdx ∧ next.regs.get .rsp = s.regs.get .rsp := by
  obtain ⟨loaded, running, pc⟩ := valid
  have pc' : s.rip = base + 60 := pc
  have phase₀ : ValidAt base 19 s := ⟨loaded, running, pc⟩
  have phase₁ : ValidAt base 20 (testTenth s) := ⟨loaded, running, by
    change s.rip + 3 = _
    rw [pc, BitVec.add_assoc]
    rfl⟩
  have step₀ := tenth_test s running
  have step₁ := tenth_zero_branch base s running pc' canonicalFinish
  simp only [loadedByte, tenth_zero_value, decide_eq_true_eq] at step₁
  by_cases zero : byte = 0
  · simp only [tenthSites, tenthBranch, zero, if_pos, ValidPath, replay, step₀, step₁, and_true]
    exact ⟨⟨phase₀, phase₁⟩, rfl, rfl, running, rfl, rfl, rfl, rfl⟩
  · let t₂ := (testTenth s).setRip (base + 65)
    let t₃ := maskTenth t₂
    let t₄ := compareTenth t₃
    have step₁' : stepAt 20 (testTenth s) = t₂ := by simpa only [zero, if_false] using step₁
    have step₂ : stepAt 21 t₂ = t₃ := tenth_mask _ running
    have step₃ : stepAt 22 t₃ = t₄ := tenth_compare _ running
    have pc₃ : t₃.rip = base + 72 := by
      change base + 65 + 7 = _
      rw [BitVec.add_assoc]
      rfl
    have phase₂ : ValidAt base 21 t₂ := ⟨loaded, running, rfl⟩
    have phase₃ : ValidAt base 22 t₃ := ⟨loaded, running, pc₃⟩
    have phase₄ : ValidAt base 23 t₄ := ⟨loaded, running, by
      change t₃.rip + 7 = _
      rw [pc₃, BitVec.add_assoc]
      rfl⟩
    have mask : t₃.regs.get .r10 =
        Value.trunc .d (Value.trunc .d (Value.trunc .d (byte.zeroExtend 64) &&& 254)) := by
      change Value.trunc .d (maskedTenth t₂) = _
      unfold maskedTenth
      rw [show t₂.regs.get .r10 = s.regs.get .r10 from rfl, loadedByte]
    have step₄ := tenth_bad_branch base t₃ running pc₃ canonicalMalformed
    simp only [mask, tenth_kind, decide_eq_true_eq] at step₄
    by_cases cont : byte = 128 ∨ byte = 129
    · let t₅ := t₄.setRip (base + 81)
      let t₆ := compareOriginal t₅
      have step₄' : stepAt 23 t₄ = t₅ := by simpa only [cont, if_pos] using step₄
      have step₅ : stepAt 24 t₅ = t₆ := original_compare _ running
      have phase₅ : ValidAt base 24 t₅ := ⟨loaded, running, rfl⟩
      have phase₆ : ValidAt base 25 t₆ := ⟨loaded, running, by
        change base + 81 + 4 = _
        rw [BitVec.add_assoc]
        rfl⟩
      have step₆ : stepAt 25 t₆ =
          t₆.setRip (if s.regs.get .r11 = 10 then base + 99 else base + 87) :=
        original_branch base t₅ running rfl canonicalTruncate
      simp only [tenthSites, tenthBranch, zero, cont, if_false, if_pos, true_and,
        ValidPath, replay, step₀, step₁', step₂, step₃, step₄', step₅, step₆, and_true]
      refine ⟨⟨phase₀, phase₁, phase₂, phase₃, phase₄, phase₅, phase₆⟩, ?_⟩
      split <;> exact ⟨rfl, rfl, running, rfl, rfl, rfl, rfl⟩
    · have step₄' : stepAt 23 t₄ = t₄.setRip (base + 87) := by
        simpa only [cont, if_false] using step₄
      simp only [tenthSites, tenthBranch, zero, cont, if_false, false_and,
        ValidPath, replay, step₀, step₁', step₂, step₃, step₄', and_true]
      exact ⟨⟨phase₀, phase₁, phase₂, phase₃, phase₄⟩, rfl, rfl, running, rfl, rfl, rfl, rfl⟩

end Libp2p.VarintGet.X86_64
