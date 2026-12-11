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

private theorem operandReg (s : Cpu) (reg : GPR) : operandValue s (.reg reg) = s.regs.get reg := by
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
      (t.regs = s.regs ∨ t.regs = s.regs.set .rax (s.regs.rax - s.regs.get offset)) := by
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
    refine ⟨_, ?_, ?_, running, mem, Or.inl regs⟩
    · simpa only [rejected, if_true] using first
    · simpa only [rejected, room, if_true, Bool.false_eq_true, if_false] using atSub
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
    refine ⟨_, ?_, ?_, endLive, endMem.trans (midMem.trans mem), Or.inr endRegs⟩
    · simpa only [if_neg rejected] using first.trans (middle.trans last)
    · rw [endPC, flipped]
      cases machineRoom (s.regs.get offset) s.regs.r10 s.regs.rax <;> rfl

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
