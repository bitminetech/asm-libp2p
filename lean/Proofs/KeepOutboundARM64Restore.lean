import Proofs.KeepOutboundARM64Frame

namespace Libp2p.KeepOutbound.ARM64

open Arm64

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 3000000 in
theorem restoreFrame {base : Address} {initial s : State}
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base 59)
    (aligned : s.spAligned = true) (stack : s.sp = stackBase initial)
    (readable : ∀ i < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i)) 8 = true)
    (savedLink : s.mem.read64 s.sp = initial.readReg64 .x29 ∧
      s.mem.read64 (s.sp + 8#64) = initial.readReg64 .lr)
    (saved : ∀ i < 10, s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * (i + 2))) =
      initial.readReg64 (.gpr (BitVec.ofNat 5 (19 + i)))) :
    ∃ t, Run base (restoreEvents base s.sp) s t ∧ t.pc = initial.readReg64 .lr ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = initial.sp ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧
      (∀ i < 10, t.readReg64 (.gpr (BitVec.ofNat 5 (19 + i))) =
        initial.readReg64 (.gpr (BitVec.ofNat 5 (19 + i)))) ∧
      t.readReg64 .x29 = initial.readReg64 .x29 ∧ t.readReg64 .lr = initial.readReg64 .lr ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  let a59 := (((s.writeReg64 (.gpr 27) (s.mem.read64 (s.sp + 80#64))).writeReg64
    (.gpr 28) (s.mem.read64 (s.sp + 88#64))).advancePC)
  have r59 : Step base 59 s a59 (some ⟨s.sp + 80,16,false⟩) := by
    have first : s.mem.canRead (s.sp + 80#64) 8 = true := readable 10 (by decide)
    have last : s.mem.canRead (s.sp + 80#64 + 8#64) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 11 (by decide)
    simpa only [BitVec.add_assoc] using
      restorePair (s := s) ⟨59, by decide⟩ image live pc
        (.gpr 27) (.gpr 28) 80 (by decide +kernel) aligned first last
  have p59 : a59.pc = atSite base 60 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact nextPC base 59
  let a60 := (((a59.writeReg64 (.gpr 25) (s.mem.read64 (s.sp + 64#64))).writeReg64
    (.gpr 26) (s.mem.read64 (s.sp + 72#64))).advancePC)
  have r60 : Step base 60 a59 a60 (some ⟨s.sp + 64,16,false⟩) := by
    have first : a59.mem.canRead (a59.sp + 64#64) 8 = true := readable 8 (by decide)
    have last : a59.mem.canRead (a59.sp + 64#64 + 8#64) 8 = true := by
      change s.mem.canRead (s.sp + 64#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 9 (by decide)
    simpa only [BitVec.add_assoc] using
      restorePair (s := a59) ⟨60, by decide⟩ image live p59
        (.gpr 25) (.gpr 26) 64 (by decide +kernel) aligned first last
  have p60 : a60.pc = atSite base 61 := by
    change a59.pc + 4#64 = _
    rw [p59]
    exact nextPC base 60
  let a61 := (((a60.writeReg64 (.gpr 23) (s.mem.read64 (s.sp + 48#64))).writeReg64
    (.gpr 24) (s.mem.read64 (s.sp + 56#64))).advancePC)
  have r61 : Step base 61 a60 a61 (some ⟨s.sp + 48,16,false⟩) := by
    have first : a60.mem.canRead (a60.sp + 48#64) 8 = true := readable 6 (by decide)
    have last : a60.mem.canRead (a60.sp + 48#64 + 8#64) 8 = true := by
      change s.mem.canRead (s.sp + 48#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 7 (by decide)
    simpa only [BitVec.add_assoc] using
      restorePair (s := a60) ⟨61, by decide⟩ image live p60
        (.gpr 23) (.gpr 24) 48 (by decide +kernel) aligned first last
  have p61 : a61.pc = atSite base 62 := by
    change a60.pc + 4#64 = _
    rw [p60]
    exact nextPC base 61
  let a62 := (((a61.writeReg64 (.gpr 21) (s.mem.read64 (s.sp + 32#64))).writeReg64
    (.gpr 22) (s.mem.read64 (s.sp + 40#64))).advancePC)
  have r62 : Step base 62 a61 a62 (some ⟨s.sp + 32,16,false⟩) := by
    have first : a61.mem.canRead (a61.sp + 32#64) 8 = true := readable 4 (by decide)
    have last : a61.mem.canRead (a61.sp + 32#64 + 8#64) 8 = true := by
      change s.mem.canRead (s.sp + 32#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 5 (by decide)
    simpa only [BitVec.add_assoc] using
      restorePair (s := a61) ⟨62, by decide⟩ image live p61
        (.gpr 21) (.gpr 22) 32 (by decide +kernel) aligned first last
  have p62 : a62.pc = atSite base 63 := by
    change a61.pc + 4#64 = _
    rw [p61]
    exact nextPC base 62
  let a63 := (((a62.writeReg64 (.gpr 19) (s.mem.read64 (s.sp + 16#64))).writeReg64
    (.gpr 20) (s.mem.read64 (s.sp + 24#64))).advancePC)
  have r63 : Step base 63 a62 a63 (some ⟨s.sp + 16,16,false⟩) := by
    have first : a62.mem.canRead (a62.sp + 16#64) 8 = true := readable 2 (by decide)
    have last : a62.mem.canRead (a62.sp + 16#64 + 8#64) 8 = true := by
      change s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 3 (by decide)
    simpa only [BitVec.add_assoc] using
      restorePair (s := a62) ⟨63, by decide⟩ image live p62
        (.gpr 19) (.gpr 20) 16 (by decide +kernel) aligned first last
  have p63 : a63.pc = atSite base 64 := by
    change a62.pc + 4#64 = _
    rw [p62]
    exact nextPC base 63
  let a64 := ((((a63.writeReg64 .sp (s.sp + 112#64)).writeReg64 .x29
    (s.mem.read64 s.sp)).writeReg64 .lr (s.mem.read64 (s.sp + 8#64))).advancePC)
  have r64 : Step base 64 a63 a64 (some ⟨s.sp,16,false⟩) :=
    restoreLink image live p63 aligned (by simpa using readable 0 (by decide)) (readable 1 (by decide))
  have p64 : a64.pc = atSite base 65 := by
    change a63.pc + 4#64 = _
    rw [p63]
    exact nextPC base 64
  have r65 := returnLink (s := a64) image live p64
  let t := a64.setPC (a64.readReg64 .lr)
  have readLink : a64.readReg64 .lr = initial.readReg64 .lr := by
    exact savedLink.2
  refine ⟨t, .next r59 (.next r60 (.next r61 (.next r62 (.next r63
    (.next r64 (.next r65 (.done t))))))), readLink, rfl, rfl, ?_, rfl, ?_, savedLink.1, readLink, rfl⟩
  · change s.sp + 112#64 = initial.sp
    rw [stack, stackBase, BitVec.sub_add_cancel]
  · intro i bound
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases choices with h | h | h | h | h | h | h | h | h | h <;> subst i
    all_goals
      simp only [t, a64, a63, a62, a61, a60, a59, State.setPC, State.advancePC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write] at *
      first
      | exact saved 0 (by decide)
      | exact saved 1 (by decide)
      | exact saved 2 (by decide)
      | exact saved 3 (by decide)
      | exact saved 4 (by decide)
      | exact saved 5 (by decide)
      | exact saved 6 (by decide)
      | exact saved 7 (by decide)
      | exact saved 8 (by decide)
      | exact saved 9 (by decide)


theorem clearStatus {base : Address} {s : State}
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base 58) :
    let t := (s.writeReg64 .x0 0).setPC (atSite base 59)
    Step base 58 s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = 0 ∧ t.sp = s.sp := by
  let inst := Instr.moveWide .W64 .MOVZ .x0 0 0
  have step := stepAt image live ⟨58, by decide⟩ pc (inst := inst) (by decide +kernel) trivial
  have ahead : s.pc + 4#64 = atSite base 59 := pc ▸ nextPC base 58
  have effect : (program base).evalInst inst s = (s.writeReg64 .x0 0).setPC (atSite base 59) := by
    change (s.writeReg64 .x0 0).setPC (s.pc + 4#64) = _
    rw [ahead]
  rw [effect] at step
  exact ⟨step, rfl, rfl, rfl⟩

end Libp2p.KeepOutbound.ARM64
