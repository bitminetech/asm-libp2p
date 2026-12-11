import Proofs.CopyX86_64Guards

namespace Libp2p.Copy.X86_64

open X86

def roomRejected (extent offset count : Val) : Bool :=
  comparison .b extent offset || comparison .b (extent - offset) count

theorem roomRejected_exact (extent offset count : Val) :
    roomRejected extent offset count = !machineRoom offset count extent := by
  simp only [roomRejected, comparison, Cc.eval, machineRoom]
  by_cases h : extent.toNat < offset.toNat
  · simp [h, show ¬ offset.toNat ≤ extent.toNat by omega, ← Nat.not_le]
  · simp [h, show offset.toNat ≤ extent.toNat by omega, ← Nat.not_le]

def overlapRejected (destination source count : Val) : Bool :=
  !comparison .be destination source && comparison .b (destination - source) count

theorem overlapRejected_exact (destination source count : Val) :
    overlapRejected destination source count = !machineForwardSafe source destination count := by
  simp only [overlapRejected, comparison, Cc.eval, machineForwardSafe]
  by_cases h : destination.toNat < source.toNat
  · simp [h, show destination.toNat ≤ source.toNat by omega]
  · by_cases same : destination = source
    · subst destination
      simp
    · have different : (destination == source) = false := by simpa using same
      have strict : source.toNat < destination.toNat := by
        have unequal : destination.toNat ≠ source.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
        omega
      simp [h, different, show ¬ destination.toNat ≤ source.toNat by omega, ← Nat.not_le]

theorem operandReg (s : Cpu) (reg : GPR) : operandValue s (.reg reg) = s.regs.get reg := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [operandValue, Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask, mask]

inductive RoomCheck : Site → Site → Site → Site → Site → Site → GPR → Val → Val → Prop where
  | destination : RoomCheck 3 4 5 6 7 8 .r11 126 118
  | source : RoomCheck 25 26 27 28 29 30 .r9 63 55

theorem checkRoom {base : Val} {s : Cpu} {cmp jcc sub cmpCount jccCount next : Site}
    {offset : GPR} {firstDisp secondDisp : Val}
    (check : RoomCheck cmp jcc sub cmpCount jccCount next offset firstDisp secondDisp)
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base cmp)
    (canJump : canonical (sitePC base 50) = true) :
    ∃ t, Run base
        (if comparison .b s.regs.rax (s.regs.get offset) then [cmp, jcc]
          else [cmp, jcc, sub, cmpCount, jccCount]) s t ∧
      t.rip = sitePC base
        (if machineRoom (s.regs.get offset) s.regs.r10 s.regs.rax then next else 50) ∧
      t.ms = none ∧ t.mem = s.mem ∧
      t.regs = (if comparison .b s.regs.rax (s.regs.get offset)
        then s.regs else s.regs.set .rax (s.regs.rax - s.regs.get offset)) := by
  have firstPair : CompareBranch cmp jcc 50 sub .rax (.reg offset) 3 .b firstDisp := by
    cases check
    · exact .destinationOffset
    · exact .sourceOffset
  have secondPair : CompareBranch cmpCount jccCount 50 next .rax (.reg .r10) 3 .b secondDisp := by
    cases check
    · exact .destinationCount
    · exact .sourceCount
  have subtract : RegisterStep sub .rax offset (· - ·) := by
    cases check
    · exact .remainingDestination
    · exact .remainingSource
  obtain ⟨first, atSub, regs, mem, running⟩ := compareBranch firstPair image live pc canJump
  rw [operandReg] at atSub
  change _ = sitePC base (if comparison .b s.regs.rax (s.regs.get offset) then 50 else sub) at atSub
  have exactRoom := roomRejected_exact s.regs.rax (s.regs.get offset) s.regs.r10
  by_cases rejected : comparison .b s.regs.rax (s.regs.get offset) = true
  · have room : machineRoom (s.regs.get offset) s.regs.r10 s.regs.rax = false := by
      simp [roomRejected, rejected] at exactRoom
      exact exactRoom
    refine ⟨_, ?_, ?_, running, mem, ?_⟩
    · simpa only [rejected, if_true] using first
    · simpa only [rejected, room, if_true, Bool.false_eq_true, if_false] using atSub
    · simpa only [if_pos rejected] using regs
  · have subPC : (step instructions[jcc.val]! (step instructions[cmp.val]! s)).rip = sitePC base sub := by simpa only [if_neg rejected] using atSub
    have delta : offsets[sub.val] + 3 = offsets[cmpCount.val] := by cases check <;> rfl
    obtain ⟨middle, atCount, midLive, midMem, midRegs⟩ :=
      registerStep subtract delta (mem ▸ image) running subPC
    obtain ⟨last, endPC, endRegs, endMem, endLive⟩ :=
      compareBranch secondPair ((midMem.trans mem) ▸ image) midLive atCount canJump
    rw [operandReg, midRegs, regs] at endPC
    rw [midRegs, regs] at endRegs
    change _ = sitePC base (if comparison .b (s.regs.rax - s.regs.get offset) s.regs.r10 then 50 else next) at endPC
    have flipped : comparison .b (s.regs.rax - s.regs.get offset) s.regs.r10 =
        !machineRoom (s.regs.get offset) s.regs.r10 s.regs.rax := by
      simpa [roomRejected, rejected] using exactRoom
    refine ⟨_, ?_, ?_, endLive, endMem.trans (midMem.trans mem), ?_⟩
    · simpa only [if_neg rejected] using first.trans (middle.trans last)
    · rw [endPC, flipped]
      cases machineRoom (s.regs.get offset) s.regs.r10 s.regs.rax <;> rfl
    · simpa only [if_neg rejected] using endRegs

theorem readDestination {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 0) :
    ∃ t, Run base [0, 1, 2] s t ∧ t.rip = sitePC base 3 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = ((s.regs.set .r10 (s.mem.readSize .q (s.regs.rdi + 40))).set
        .r11 (s.mem.readSize .q (s.regs.rdi + 32))).set .rax
          (s.mem.readSize .q (s.regs.rdi + 16)) := by
  obtain ⟨first, atOne, aLive, aMem, aRegs⟩ :=
    descriptorStep (next := 1) .count (by rfl) image live pc
  obtain ⟨second, atTwo, bLive, bMem, bRegs⟩ :=
    descriptorStep (next := 2) .destination (by rfl) (aMem ▸ image) aLive atOne
  obtain ⟨third, atThree, tLive, tMem, tRegs⟩ :=
    descriptorStep (next := 3) .stateExtent (by rfl) ((bMem.trans aMem) ▸ image) bLive atTwo
  refine ⟨_, first.trans (second.trans third), atThree, tLive, tMem.trans (bMem.trans aMem), ?_⟩
  rw [tRegs, bRegs, aRegs, bMem, aMem]
  rfl

theorem readSource {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 8) :
    ∃ t, Run base [8, 9, 10] s t ∧ t.rip = sitePC base 11 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = ((s.regs.set .r9 (s.mem.readSize .q (s.regs.rdi + 24))).set
        .rax (s.mem.readSize .q (s.regs.rdi + 8))).set .rcx
          (s.mem.readSize .q (s.regs.rdi + 0)) := by
  obtain ⟨first, atNine, aLive, aMem, aRegs⟩ :=
    descriptorStep (next := 9) .source (by rfl) image live pc
  obtain ⟨second, atTen, bLive, bMem, bRegs⟩ :=
    descriptorStep (next := 10) .sourceExtent (by rfl) (aMem ▸ image) aLive atNine
  obtain ⟨third, atEleven, tLive, tMem, tRegs⟩ :=
    descriptorStep (next := 11) .mode (by rfl) ((bMem.trans aMem) ▸ image) bLive atTen
  refine ⟨_, first.trans (second.trans third), atEleven, tLive, tMem.trans (bMem.trans aMem), ?_⟩
  rw [tRegs, bRegs, aRegs, bMem, aMem]
  rfl

theorem chooseMode {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 11)
    (separateJump : canonical (sitePC base 25) = true)
    (invalidJump : canonical (sitePC base 52) = true) :
    ∃ t, Run base (if s.regs.rcx = 0#64 then [11, 12] else
        if s.regs.rcx ≠ 1#64 then [11, 12, 13, 14] else [11, 12, 13, 14, 15, 16]) s t ∧
      t.rip = sitePC base (if s.regs.rcx = 0#64 then 25 else
        if s.regs.rcx ≠ 1#64 ∨ s.regs.rax ≠ 0#64 then 52 else 17) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  obtain ⟨first, nextPC, regs, mem, running⟩ := testBranch .mode image live pc separateJump
  simp only [Cc.eval, Regs.get, beq_iff_eq] at nextPC
  change _ = sitePC base (if s.regs.rcx = 0#64 then 25 else 13) at nextPC
  by_cases separate : s.regs.rcx = 0#64
  · exact ⟨_, by simpa only [if_pos separate] using first,
      by simpa only [if_pos separate] using nextPC, regs, mem, running⟩
  · rw [if_neg separate] at nextPC ⊢
    obtain ⟨second, checkedPC, bRegs, bMem, bLive⟩ :=
      compareBranch .mode (mem ▸ image) running nextPC invalidJump
    change _ = sitePC base (if comparison .ne _ (1#64) then 52 else 15) at checkedPC
    have negBeq (x y : Val) : ((! (x == y)) = true) ↔ x ≠ y := by simp
    simp only [comparison, Cc.eval, regs, Regs.get, negBeq] at checkedPC
    by_cases bad : s.regs.rcx ≠ 1#64
    · refine ⟨_, ?_, ?_, bRegs.trans regs, bMem.trans mem, bLive⟩
      · simpa only [if_pos bad] using first.trans second
      · simpa [separate, bad] using checkedPC
    · rw [if_neg bad] at checkedPC
      obtain ⟨third, acceptedPC, tRegs, tMem, tLive⟩ :=
        testBranch .extent ((bMem.trans mem) ▸ image) bLive checkedPC invalidJump
      simp only [Cc.eval, bRegs, regs, Regs.get, negBeq] at acceptedPC
      refine ⟨_, ?_, ?_, tRegs.trans (bRegs.trans regs),
        tMem.trans (bMem.trans mem), tLive⟩
      · simpa only [if_neg bad] using first.trans (second.trans third)
      · simpa [separate, bad] using acceptedPC

theorem checkOverlap {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 17)
    (orderedJump : canonical (sitePC base 23) = true)
    (invalidJump : canonical (sitePC base 52) = true) :
    ∃ t, Run base (if comparison .be s.regs.r11 s.regs.r9 then [17, 18]
          else [17, 18, 19, 20, 21, 22]) s t ∧
      t.rip = sitePC base (if machineForwardSafe s.regs.r9 s.regs.r11 s.regs.r10 then 23 else 52) ∧
      t.mem = s.mem ∧ t.ms = none ∧
      (t.regs = s.regs ∨ t.regs = s.regs.set .r8 (s.regs.r11 - s.regs.r9)) := by
  obtain ⟨first, nextPC, regs, mem, running⟩ :=
    compareBranch .order image live pc orderedJump
  rw [operandReg] at nextPC
  change _ = sitePC base (if comparison .be s.regs.r11 s.regs.r9 then 23 else 19) at nextPC
  have exactCheck := overlapRejected_exact s.regs.r11 s.regs.r9 s.regs.r10
  by_cases ordered : comparison .be s.regs.r11 s.regs.r9 = true
  · have safe : machineForwardSafe s.regs.r9 s.regs.r11 s.regs.r10 = true := by
      simpa [overlapRejected, ordered] using exactCheck
    refine ⟨_, ?_, ?_, mem, running, Or.inl regs⟩
    · simpa only [if_pos ordered] using first
    · simpa only [if_pos ordered, if_pos safe] using nextPC
  · rw [if_neg ordered] at nextPC ⊢
    obtain ⟨second, atGap, aLive, aMem, aRegs⟩ :=
      registerStep (next := 20) .copyGap (by rfl) (mem ▸ image) running nextPC
    obtain ⟨third, atCmp, bLive, bMem, bRegs⟩ :=
      registerStep (next := 21) .gap (by rfl) ((aMem.trans mem) ▸ image) aLive atGap
    obtain ⟨fourth, atEnd, tRegs, tMem, tLive⟩ :=
      compareBranch .overlap ((bMem.trans (aMem.trans mem)) ▸ image) bLive atCmp invalidJump
    rw [operandReg, bRegs, aRegs, regs] at atEnd
    rw [bRegs, aRegs, regs] at tRegs
    change _ = sitePC base (if comparison .b (s.regs.r11 - s.regs.r9) s.regs.r10 then 52 else 23) at atEnd
    have diff : comparison .b (s.regs.r11 - s.regs.r9) s.regs.r10 =
        !machineForwardSafe s.regs.r9 s.regs.r11 s.regs.r10 := by
      simpa [overlapRejected, ordered] using exactCheck
    refine ⟨_, first.trans (second.trans (third.trans fourth)), ?_,
      tMem.trans (bMem.trans (aMem.trans mem)), tLive, Or.inr ?_⟩
    · rw [atEnd, diff]
      cases machineForwardSafe s.regs.r9 s.regs.r11 s.regs.r10 <;> rfl
    · exact tRegs

theorem formAddresses {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 30) :
    ∃ t, Run base [30, 31] s t ∧ t.rip = sitePC base 32 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rsi = s.regs.rsi + s.regs.r9 ∧
      t.regs.rdx = s.regs.rdx + s.regs.r11 ∧ t.regs.r10 = s.regs.r10 := by
  obtain ⟨first, atNext, aLive, aMem, aRegs⟩ :=
    registerStep (next := 31) .formSource (by rfl) image live pc
  obtain ⟨second, atEnd, tLive, tMem, tRegs⟩ :=
    registerStep (next := 32) .formDestination (by rfl) (aMem ▸ image) aLive atNext
  refine ⟨_, first.trans second, atEnd, tLive, tMem.trans aMem, ?_⟩
  rw [tRegs, aRegs]
  exact ⟨rfl, rfl, rfl⟩

end Libp2p.Copy.X86_64
