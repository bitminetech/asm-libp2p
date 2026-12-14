import Requirements.KeepOutboundARM64

namespace Libp2p.KeepOutbound.ARM64

open Arm64

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

def Step (base : Address) (n : Nat) (s t : State) : Prop :=
  ∃ access, access.1 = atSite base n ∧ Retires base [access] s t

inductive Run (base : Address) : List Nat → State → State → Prop where
  | done (s : State) : Run base [] s s
  | next {n ns s t u} : Step base n s t → Run base ns t u → Run base (n :: ns) s u

theorem stepAt {base : Address} {s : State} (image : HasImage base s.mem)
    (live : s.status = .Running) (i : Fin words.length) (pc : s.pc = atSite base i.val)
    {inst : Instr} (decoded : instructions[i.val]! = inst) (allowed : granted s inst) :
    Step base i.val s ((program base).evalInst inst s) := by
  have fetch := fetch_instruction image i
  have indexed : instructions[i.val] = inst :=
    (getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)).symm.trans decoded
  have fetched : (program base).fetchMem s.mem s.pc = some inst := by
    rw [pc]
    exact fetch.trans (congrArg some indexed)
  have address : (observe s inst).1 = s.pc := by cases inst <;> rfl
  exact ⟨observe s inst, address.trans pc, .step live fetched allowed (.done _)⟩

theorem nextPC (base : Address) (site : Nat) :
    atSite base site + 4 = atSite base (site + 1) := by
  simp only [atSite, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

def stackBase (s : State) : Address := s.sp - 112#64

theorem saveLink {base : Address} {s : State}
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base 0)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (stackBase s) 8 = true)
    (w1 : s.mem.canWrite (stackBase s + 8#64) 8 = true) :
    Step base 0 s (((s.setMem ((s.mem.write64 (stackBase s) (s.readReg64 .x29)).write64
      (stackBase s + 8#64) (s.readReg64 .lr))).writeReg64 .sp (stackBase s)).advancePC) := by
  let instr := Instr.stp .W64 .x29 .lr (.PreIndex .sp (-112#64))
  have decoded : instructions[0]! = instr := by decide +kernel
  have bits : stackBase s = s.sp + 18446744073709551504#64 := by
    unfold stackBase
    rw [BitVec.sub_eq_add_neg]
    rfl
  have allowed : granted s instr := by
    change s.mem.canWrite (s.sp + (-112#64)) 8 = true ∧
      s.mem.canWrite (s.sp + (-112#64) + 8) 8 = true
    have displacement : (-112#64) = 18446744073709551504#64 := rfl
    rw [displacement, ← bits]
    exact ⟨w0, w1⟩
  have step := stepAt image live ⟨0, by decide⟩ pc decoded allowed
  rw [bits] at w0 w1 ⊢
  have effect : (program base).evalInst instr s =
      (((s.setMem ((s.mem.write64 (s.sp + 18446744073709551504#64) (s.readReg64 .x29)).write64
        (s.sp + 18446744073709551504#64 + 8#64) (s.readReg64 .lr))).writeReg64
        .sp (s.sp + 18446744073709551504#64)).advancePC) := by
    simp [instr, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
      State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]
  exact effect ▸ step

theorem restoreLink {base : Address} {s : State}
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base 64)
    (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Step base 64 s ((((s.writeReg64 .sp (s.sp + 112#64)).writeReg64 .x29
      (s.mem.read64 s.sp)).writeReg64 .lr (s.mem.read64 (s.sp + 8#64))).advancePC) := by
  let instr := Instr.ldp .W64 false .x29 .lr (.PostIndex .sp 112#64)
  have decoded : instructions[64]! = instr := by decide +kernel
  have allowed : granted s instr := ⟨r0, r1⟩
  have step := stepAt image live ⟨64, by decide⟩ pc decoded allowed
  have effect : (program base).evalInst instr s =
      ((((s.writeReg64 .sp (s.sp + 112#64)).writeReg64 .x29
        (s.mem.read64 s.sp)).writeReg64 .lr (s.mem.read64 (s.sp + 8#64))).advancePC) := by
    simp [instr, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode, State.readReg64,
      checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized, State.writeReg]
  exact effect ▸ step

theorem returnLink {base : Address} {s : State}
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base 65) :
    Step base 65 s (s.setPC (s.readReg64 .lr)) := by
  have step := stepAt image live ⟨65, by decide⟩ pc (inst := .ret .lr) (by decide +kernel) trivial
  exact step

theorem savePair {base : Address} {s : State} (i : Fin words.length)
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base i.val)
    (regA regB : Reg) (disp : Address)
    (decode : instructions[i.val]! = (.stp .W64 regA regB (.Offset .sp disp)))
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + disp) 8 = true)
    (w1 : s.mem.canWrite (s.sp + disp + 8#64) 8 = true) :
    Step base i.val s ((s.setMem ((s.mem.write64 (s.sp + disp) (s.readReg64 regA)).write64
      (s.sp + disp + 8#64) (s.readReg64 regB))).advancePC) := by
  have allowed : granted s (.stp .W64 regA regB (.Offset .sp disp)) := ⟨w0, w1⟩
  have step := stepAt image live i pc decode allowed
  have effect : (program base).evalInst (.stp .W64 regA regB (.Offset .sp disp)) s =
      ((s.setMem ((s.mem.write64 (s.sp + disp) (s.readReg64 regA)).write64
        (s.sp + disp + 8#64) (s.readReg64 regB))).advancePC) := by
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
      State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]
  exact effect ▸ step

theorem restorePair {base : Address} {s : State} (i : Fin words.length)
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base i.val)
    (regA regB : Reg) (disp : Address)
    (decode : instructions[i.val]! = (.ldp .W64 false regA regB (.Offset .sp disp)))
    (aligned : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + disp) 8 = true)
    (r1 : s.mem.canRead (s.sp + disp + 8#64) 8 = true) :
    Step base i.val s (((s.writeReg64 regA (s.mem.read64 (s.sp + disp))).writeReg64
      regB (s.mem.read64 (s.sp + disp + 8#64))).advancePC) := by
  have allowed : granted s (.ldp .W64 false regA regB (.Offset .sp disp)) := ⟨r0, r1⟩
  have step := stepAt image live i pc decode allowed
  have effect : (program base).evalInst (.ldp .W64 false regA regB (.Offset .sp disp)) s =
      (((s.writeReg64 regA (s.mem.read64 (s.sp + disp))).writeReg64
        regB (s.mem.read64 (s.sp + disp + 8#64))).advancePC) := by
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
      State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
      State.writeReg]
  exact effect ▸ step

set_option maxHeartbeats 3000000 in
theorem restoreFrame {base : Address} {initial s : State}
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base 59)
    (aligned : s.spAligned = true) (stack : s.sp = stackBase initial)
    (readable : ∀ i < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i)) 8 = true)
    (savedLink : s.mem.read64 s.sp = initial.readReg64 .x29 ∧
      s.mem.read64 (s.sp + 8#64) = initial.readReg64 .lr)
    (saved : ∀ i < 10, s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * (i + 2))) =
      initial.readReg64 (.gpr (BitVec.ofNat 5 (19 + i)))) :
    ∃ t, Run base [59,60,61,62,63,64,65] s t ∧ t.pc = initial.readReg64 .lr ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = initial.sp ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧
      (∀ i < 10, t.readReg64 (.gpr (BitVec.ofNat 5 (19 + i))) =
        initial.readReg64 (.gpr (BitVec.ofNat 5 (19 + i)))) ∧
      t.readReg64 .x29 = initial.readReg64 .x29 ∧ t.readReg64 .lr = initial.readReg64 .lr := by
  let a59 := (((s.writeReg64 (.gpr 27) (s.mem.read64 (s.sp + 80#64))).writeReg64
    (.gpr 28) (s.mem.read64 (s.sp + 88#64))).advancePC)
  have r59 : Step base 59 s a59 := by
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
  have r60 : Step base 60 a59 a60 := by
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
  have r61 : Step base 61 a60 a61 := by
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
  have r62 : Step base 62 a61 a62 := by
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
  have r63 : Step base 63 a62 a63 := by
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
  have r64 : Step base 64 a63 a64 :=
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
    (.next r64 (.next r65 (.done t))))))), readLink, rfl, rfl, ?_, rfl, ?_, savedLink.1, readLink⟩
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
