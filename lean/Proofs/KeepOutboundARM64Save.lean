import Proofs.KeepOutboundARM64Frame

namespace Libp2p.KeepOutbound.ARM64

open Arm64

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def stackWord (s : State) (i : Nat) : Address :=
  if i = 0 then s.readReg64 .x29
  else if i = 1 then s.readReg64 .lr
  else s.readReg64 (.gpr (BitVec.ofNat 5 (17 + i)))

def spill (s : State) (m : Arm64.Memory) (i : Nat) : Arm64.Memory :=
  m.write64 (stackBase s + BitVec.ofNat 64 (8 * i)) (stackWord s i)

def spilled (s : State) (n : Nat) : Arm64.Memory :=
  (List.range n).foldl (spill s) s.mem

theorem spilled_zero (s : State) : spilled s 0 = s.mem := rfl

theorem spilled_succ (s : State) (n : Nat) : spilled s (n + 1) = spill s (spilled s n) n := by
  unfold spilled
  rw [List.range_succ, List.foldl_append]
  rfl

attribute [local irreducible] spilled

def saveEvents (base stack : Address) : List Access :=
  [(atSite base 0,some ⟨stack,16,true⟩),(atSite base 1,none),
   (atSite base 2,some ⟨stack + 16,16,true⟩),
   (atSite base 3,some ⟨stack + 32,16,true⟩),
   (atSite base 4,some ⟨stack + 48,16,true⟩),
   (atSite base 5,some ⟨stack + 64,16,true⟩),
   (atSite base 6,some ⟨stack + 80,16,true⟩)]

theorem saveFrame {base : Address} {s : State}
    (image : ∀ n ≤ 12, HasImage base (spilled s n))
    (live : s.status = .Running) (pc : s.pc = atSite base 0)
    (entryAligned : s.spAligned = true) (frameAligned : (s.writeReg64 .sp (stackBase s)).spAligned = true)
    (writable : ∀ n ≤ 12, ∀ i < 12,
      (spilled s n).canWrite (stackBase s + BitVec.ofNat 64 (8 * i)) 8 = true) :
    ∃ t, Run base (saveEvents base (stackBase s)) s t ∧ t.pc = atSite base 7 ∧ t.status = s.status ∧
      t.mem = spilled s 12 ∧ t.sp = stackBase s ∧
      t.readReg64 .x29 = stackBase s ∧
      (∀ reg, reg ≠ .x29 → reg ≠ .sp → t.readReg64 reg = s.readReg64 reg) := by
  let a0 := ((s.setMem (spilled s 2)).writeReg64 .sp (stackBase s)).advancePC
  let a1 := (a0.writeReg64 .x29 (stackBase s)).advancePC
  have r0 : Step base 0 s a0 (some ⟨stackBase s,16,true⟩) := by
    have first : s.mem.canWrite (stackBase s) 8 = true := by
      simpa [spilled_zero] using writable 0 (by decide) 0 (by decide)
    have last : s.mem.canWrite (stackBase s + 8#64) 8 = true := by
      simpa [spilled_zero] using writable 0 (by decide) 1 (by decide)
    have image0 : HasImage base s.mem := by simpa [spilled_zero] using image 0 (by decide)
    have step := saveLink image0 live pc entryAligned first last
    change Step base 0 s (((s.setMem (spilled s 2)).writeReg64 .sp (stackBase s)).advancePC) (some ⟨stackBase s,16,true⟩)
    rw [show spilled s 2 = spill s (spilled s 1) 1 from spilled_succ s 1,
      show spilled s 1 = spill s (spilled s 0) 0 from spilled_succ s 0, spilled_zero]
    simpa [spill, stackWord] using step
  have p0 : a0.pc = atSite base 1 := by change s.pc + 4#64 = _; rw [pc]; exact nextPC base 0
  let instr := Instr.addSubImm .W64 .ADD .x29 .sp 0 false
  have r1 : Step base 1 a0 a1 := by
    have fetched := stepAt (s := a0) (image 2 (by decide)) live ⟨1, by decide⟩ p0
      (inst := instr) (by decide +kernel) trivial
    have effect : (program base).evalInst instr a0 = a1 := by
      simp [instr, a1, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
        State.writeReg, evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
      rfl
    exact effect ▸ fetched
  have p1 : a1.pc = atSite base 2 := by change a0.pc + 4#64 = _; rw [p0]; exact nextPC base 1
  let a2 := (a1.setMem (spilled s 4)).advancePC
  have r2 : Step base 2 a1 a2 (some ⟨stackBase s + 16,16,true⟩) := by
    have first : a1.mem.canWrite (a1.sp + 16#64) 8 = true :=
      writable 2 (by decide) 2 (by decide)
    have last : a1.mem.canWrite (a1.sp + 16#64 + 8#64) 8 = true := by
      rw [BitVec.add_assoc]
      exact writable 2 (by decide) 3 (by decide)
    have write := savePair (s := a1) ⟨2, by decide⟩ (image 2 (by decide)) live p1
      (.gpr 19) (.gpr 20) 16 (by decide +kernel) frameAligned first last
    change Step base 2 a1 ((a1.setMem (spilled s 4)).advancePC) (some ⟨stackBase s + 16,16,true⟩)
    rw [show spilled s 4 = spill s (spilled s 3) 3 from spilled_succ s 3,
      show spilled s 3 = spill s (spilled s 2) 2 from spilled_succ s 2]
    simpa only [BitVec.add_assoc, spill, stackWord] using write
  have p2 : a2.pc = atSite base 3 := by
    change a1.pc + 4#64 = _
    rw [p1]
    exact nextPC base 2
  let a3 := (a2.setMem (spilled s 6)).advancePC
  have r3 : Step base 3 a2 a3 (some ⟨stackBase s + 32,16,true⟩) := by
    have first : a2.mem.canWrite (a2.sp + 32#64) 8 = true :=
      writable 4 (by decide) 4 (by decide)
    have last : a2.mem.canWrite (a2.sp + 32#64 + 8#64) 8 = true := by
      rw [BitVec.add_assoc]
      exact writable 4 (by decide) 5 (by decide)
    have write := savePair (s := a2) ⟨3, by decide⟩ (image 4 (by decide)) live p2
      (.gpr 21) (.gpr 22) 32 (by decide +kernel) frameAligned first last
    change Step base 3 a2 ((a2.setMem (spilled s 6)).advancePC) (some ⟨stackBase s + 32,16,true⟩)
    rw [show spilled s 6 = spill s (spilled s 5) 5 from spilled_succ s 5,
      show spilled s 5 = spill s (spilled s 4) 4 from spilled_succ s 4]
    simpa only [BitVec.add_assoc, spill, stackWord] using write
  have p3 : a3.pc = atSite base 4 := by
    change a2.pc + 4#64 = _
    rw [p2]
    exact nextPC base 3
  let a4 := (a3.setMem (spilled s 8)).advancePC
  have r4 : Step base 4 a3 a4 (some ⟨stackBase s + 48,16,true⟩) := by
    have first : a3.mem.canWrite (a3.sp + 48#64) 8 = true :=
      writable 6 (by decide) 6 (by decide)
    have last : a3.mem.canWrite (a3.sp + 48#64 + 8#64) 8 = true := by
      rw [BitVec.add_assoc]
      exact writable 6 (by decide) 7 (by decide)
    have write := savePair (s := a3) ⟨4, by decide⟩ (image 6 (by decide)) live p3
      (.gpr 23) (.gpr 24) 48 (by decide +kernel) frameAligned first last
    change Step base 4 a3 ((a3.setMem (spilled s 8)).advancePC) (some ⟨stackBase s + 48,16,true⟩)
    rw [show spilled s 8 = spill s (spilled s 7) 7 from spilled_succ s 7,
      show spilled s 7 = spill s (spilled s 6) 6 from spilled_succ s 6]
    simpa only [BitVec.add_assoc, spill, stackWord] using write
  have p4 : a4.pc = atSite base 5 := by
    change a3.pc + 4#64 = _
    rw [p3]
    exact nextPC base 4
  let a5 := (a4.setMem (spilled s 10)).advancePC
  have r5 : Step base 5 a4 a5 (some ⟨stackBase s + 64,16,true⟩) := by
    have first : a4.mem.canWrite (a4.sp + 64#64) 8 = true :=
      writable 8 (by decide) 8 (by decide)
    have last : a4.mem.canWrite (a4.sp + 64#64 + 8#64) 8 = true := by
      rw [BitVec.add_assoc]
      exact writable 8 (by decide) 9 (by decide)
    have write := savePair (s := a4) ⟨5, by decide⟩ (image 8 (by decide)) live p4
      (.gpr 25) (.gpr 26) 64 (by decide +kernel) frameAligned first last
    change Step base 5 a4 ((a4.setMem (spilled s 10)).advancePC) (some ⟨stackBase s + 64,16,true⟩)
    rw [show spilled s 10 = spill s (spilled s 9) 9 from spilled_succ s 9,
      show spilled s 9 = spill s (spilled s 8) 8 from spilled_succ s 8]
    simpa only [BitVec.add_assoc, spill, stackWord] using write
  have p5 : a5.pc = atSite base 6 := by
    change a4.pc + 4#64 = _
    rw [p4]
    exact nextPC base 5
  let a6 := (a5.setMem (spilled s 12)).advancePC
  have r6 : Step base 6 a5 a6 (some ⟨stackBase s + 80,16,true⟩) := by
    have first : a5.mem.canWrite (a5.sp + 80#64) 8 = true :=
      writable 10 (by decide) 10 (by decide)
    have last : a5.mem.canWrite (a5.sp + 80#64 + 8#64) 8 = true := by
      rw [BitVec.add_assoc]
      exact writable 10 (by decide) 11 (by decide)
    have write := savePair (s := a5) ⟨6, by decide⟩ (image 10 (by decide)) live p5
      (.gpr 27) (.gpr 28) 80 (by decide +kernel) frameAligned first last
    change Step base 6 a5 ((a5.setMem (spilled s 12)).advancePC) (some ⟨stackBase s + 80,16,true⟩)
    rw [show spilled s 12 = spill s (spilled s 11) 11 from spilled_succ s 11,
      show spilled s 11 = spill s (spilled s 10) 10 from spilled_succ s 10]
    simpa only [BitVec.add_assoc, spill, stackWord] using write
  have p6 : a6.pc = atSite base 7 := by
    change a5.pc + 4#64 = _
    rw [p5]
    exact nextPC base 6
  refine ⟨a6, .next r0 (.next r1 (.next r2 (.next r3 (.next r4 (.next r5 (.next r6 (.done a6))))))),
    p6, rfl, rfl, rfl, rfl, ?_⟩
  intro reg notFP notSP
  cases reg <;> simp_all [a6, a5, a4, a3, a2, a1, a0, State.readReg64, State.writeReg64,
    State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write]

end Libp2p.KeepOutbound.ARM64
